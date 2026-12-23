import Canon.Bridge.Proofs.LinkHomology.Generators

/-!
# Reading an official code as a code of the proofs, with its enhanced states

A code `Canon.UnorientedDiagram` has its over strands on the odd slots. A reading of an official
code `Diagram.PD` as such a code numbers its crossings and its circles without crossings anew and
keeps everything else. It carries the circles of every state, and so the enhanced states, to the
generators of the Khovanov bracket.

## Main definitions and results

* `Published3.Links.CodeReading P U`: the readings of the official code `P` as `U`.
* `Published3.Links.CodeReading.circleEquiv`: the circles of a state.
* `Published3.Links.CodeReading.generatorEquiv`: the enhanced states and the generators, with their
  labels in `label_generatorEquiv`.
-/

open Diagram Diagram.PD KhovanovB Canon.LinkHomology

namespace Published3.Links

/-- A reading of the official code `P` as the code `U` of the proofs: bijections of the crossings
and of the circles without crossings that carry edges to edges, slot by slot, where the over
strands of `P` are on the odd slots, as they always are in `U`. -/
structure CodeReading (P : PD) (U : Canon.UnorientedDiagram) where
  /-- The crossings. -/
  crossing : P.Crossing ≃ Fin U.numCrossings
  /-- The circles without crossings. -/
  loop : Fin P.loops ≃ Fin U.numFreeCircles
  /-- Edges are carried to edges. -/
  edge_eq : ∀ d : P.Dart, U.edge (crossing d.1, d.2) = (crossing (P.edge d).1, (P.edge d).2)
  /-- The over strands are on the odd slots. -/
  isOver_eq : ∀ d : P.Dart, P.isOver d = decide (d.2 = 1 ∨ d.2 = 3)

namespace CodeReading

variable {P : PD} {U : Canon.UnorientedDiagram} (ρ : CodeReading P U)

/-- The slot at a dart. -/
def slot : P.Dart ≃ Fin U.numCrossings × Fin 4 :=
  ρ.crossing.prodCongr (Equiv.refl (ZMod 4))

/-- The crossings with the second smoothing in a state. -/
def state : P.State ≃ Finset (Fin U.numCrossings) where
  toFun s := trueSet fun k => s (ρ.crossing.symm k)
  invFun B := fun c => decide (ρ.crossing c ∈ B)
  left_inv s := funext fun c => by simp [trueSet]
  right_inv B := Finset.ext fun k => by simp [trueSet]

/-- A crossing has the second smoothing in the one version when it has it in the other. -/
theorem crossing_mem_state_iff (s : P.State) (c : P.Crossing) :
    ρ.crossing c ∈ ρ.state s ↔ s c = true := by
  simp [state, trueSet]

/-- The smoothing arcs are carried to the smoothing arcs. -/
theorem slot_smooth (s : P.State) (d : P.Dart) :
    ρ.slot (P.smooth s d) = U.smoothPartner (ρ.state s) (ρ.slot d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (b : Bool) (i : Fin 4), (if decide (i = 1 ∨ i = 3) = b then i + 1 else i - 1) =
      (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) i else ![1, 0, 3, 2] i) := by decide
  have h1 : P.smooth s (c, i) =
      (c, if decide (i = 1 ∨ i = 3) = s c then i + 1 else i - 1) := by
    unfold smooth
    rw [ρ.isOver_eq]
    exact (apply_ite (Prod.mk c) _ _ _).symm
  rw [h1]
  exact Prod.ext rfl ((key (s c) i).trans
    (if_congr (ρ.crossing_mem_state_iff s c) rfl rfl).symm)

/-- Two darts are on one circle of a state exactly when the slots are. -/
theorem dartCircle_eq_iff (s : P.State) (d d' : P.Dart) :
    P.dartCircle s d = P.dartCircle s d' ↔
      U.circleThrough (ρ.state s) (ρ.slot d) = U.circleThrough (ρ.state s) (ρ.slot d') := by
  rw [P.dartCircle_eq_iff_circleSetoid, U.circleThrough_eq_iff]
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact .rel _ _ (Or.inl (ρ.edge_eq a))
      · exact .rel _ _ (Or.inr (ρ.slot_smooth s a).symm)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    have key : ∀ x y, U.stateSetoid (ρ.state s) x y →
        StateCircles.circleSetoid P.edge (P.smooth s) (ρ.slot.symm x) (ρ.slot.symm y) := by
      intro x y hxy
      induction hxy with
      | rel a b hab =>
        obtain ⟨a, rfl⟩ := ρ.slot.surjective a
        rw [Equiv.symm_apply_apply]
        rcases hab with rfl | rfl
        · exact .rel _ _ (Or.inl ((Equiv.symm_apply_eq _).2 (ρ.edge_eq a)))
        · exact .rel _ _ (Or.inr ((Equiv.symm_apply_eq _).2 (ρ.slot_smooth s a).symm))
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using key _ _ h

/-- The circle of a state that a circle of the official code is read as. -/
def circleMap (s : P.State) : P.Circle s → U.Circle (ρ.state s) :=
  Sum.elim (fun d => U.circleThrough (ρ.state s) (ρ.slot d.1)) fun l => .inr (ρ.loop l)

/-- The circle through a dart is read as the circle through the slot. -/
theorem circleMap_dartCircle (s : P.State) (d : P.Dart) :
    ρ.circleMap s (P.dartCircle s d) = U.circleThrough (ρ.state s) (ρ.slot d) :=
  (ρ.dartCircle_eq_iff s _ d).1 ((P.dartCircle_eq_iff_circleSetoid s _ d).2
    (Setoid.symm' _ (P.circleSetoid_circleRoot s d)))

/-- Every circle of a state is read once. -/
theorem bijective_circleMap (s : P.State) : Function.Bijective (ρ.circleMap s) := by
  constructor
  · intro C C' hC
    rcases P.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases P.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [circleMap_dartCircle, circleMap_dartCircle] at hC
      exact (ρ.dartCircle_eq_iff s x y).2 hC
    · rw [circleMap_dartCircle] at hC
      exact absurd hC Sum.inl_ne_inr
    · rw [circleMap_dartCircle] at hC
      exact absurd hC Sum.inr_ne_inl
    · exact congrArg _ (ρ.loop.injective (Sum.inr.inj hC))
  · intro C
    obtain ⟨x | i, rfl⟩ := U.circleOf_surjective (ρ.state s) C
    · obtain ⟨d, rfl⟩ := ρ.slot.surjective x
      exact ⟨_, ρ.circleMap_dartCircle s d⟩
    · exact ⟨P.loopCircle s (ρ.loop.symm i), congrArg Sum.inr (ρ.loop.apply_symm_apply i)⟩

/-- **The circles of a state** in the two versions. -/
noncomputable def circleEquiv (s : P.State) : P.Circle s ≃ U.Circle (ρ.state s) :=
  Equiv.ofBijective _ (ρ.bijective_circleMap s)

/-- The circle through a dart corresponds to the circle through the slot. -/
theorem circleEquiv_dartCircle (s : P.State) (d : P.Dart) :
    ρ.circleEquiv s (P.dartCircle s d) = U.circleThrough (ρ.state s) (ρ.slot d) :=
  ρ.circleMap_dartCircle s d

/-- The circles without crossings correspond as the reading says. -/
theorem circleEquiv_loopCircle (s : P.State) (l : Fin P.loops) :
    ρ.circleEquiv s (P.loopCircle s l) = .inr (ρ.loop l) :=
  rfl

/-- **The enhanced states are the generators**: a reading carries the state and the labels, of
which `false` is `1` and `true` is `x`. -/
noncomputable def generatorEquiv : EnhancedState P ≃ KhovanovGenerator U :=
  (EnhancedState.equivSigma P).trans
    ((Equiv.sigmaCongr ρ.state fun s => (ρ.circleEquiv s).arrowCongr labelEquiv).trans
      (KhovanovGenerator.equivSigma U).symm)

/-- The state of the generator of an enhanced state. -/
theorem state_generatorEquiv (S : EnhancedState P) :
    (ρ.generatorEquiv S).state = ρ.state S.state :=
  rfl

/-- The label of a circle of the generator of an enhanced state. -/
theorem label_generatorEquiv (S : EnhancedState P) (C : P.Circle S.state) :
    (ρ.generatorEquiv S).label (ρ.circleEquiv S.state C) = labelEquiv (S.label C) :=
  congrArg (fun C => labelEquiv (S.label C)) ((ρ.circleEquiv S.state).symm_apply_apply C)

end CodeReading

end Published3.Links
