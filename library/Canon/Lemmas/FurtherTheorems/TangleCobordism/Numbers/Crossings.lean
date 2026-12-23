import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureDatum

/-!
# Numbers of crossings

Two marked link diagrams that agree outside a disc without crossings have equally many crossings.
If they are closed tangle diagrams with the same outside, the tangle diagrams have equally many
crossings modulo two.

## Main results

* `FurtherTheorems.TangleCobordism.numCrossings_eq_of_hasInside`: links.
* `FurtherTheorems.TangleCobordism.numCrossings_add_eq_zero`: tangles.
-/

open KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation}

section Links

variable {L : DiscMatching X Y} {a a' k k' : ℕ}

/-- If no crossing of the first diagram is inside the disc, the second one has at least as many. -/
theorem numCrossings_le_of_hasInside (h : L.HasInside 0 a k)
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r') :
    X.1.numCrossings ≤ Y.1.numCrossings := by
  have h1 : ∀ x : X.1.Crossing, ∃ y : Y.1.Crossing, .inl y ∈ L.positions (.inl x) := by
    intro x
    have h2 : L.positions (.inl x) ≠ none := fun e =>
      (Nat.card_eq_zero.1 h.1).elim (fun h => h.elim ⟨x, e⟩) fun h => h.not_finite inferInstance
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h2
    rcases r with y | y | y
    · exact ⟨y, hr⟩
    · exact absurd (hL _ _ hr) Sum.inl_ne_inr
    · exact absurd (hL _ _ hr) Sum.inl_ne_inr
  choose f hf using h1
  have h2 : Function.Injective f := fun x y e =>
    Sum.inl.inj (L.positions.inj (hf x) (e ▸ hf y))
  simpa using Fintype.card_le_of_injective f h2

/-- Diagrams that agree outside a disc without crossings have equally many crossings. -/
theorem numCrossings_eq_of_hasInside (h : L.HasInside 0 a k) (h' : L.symm.HasInside 0 a' k')
    (hL : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r') :
    X.1.numCrossings = Y.1.numCrossings :=
  le_antisymm (numCrossings_le_of_hasInside h hL) (numCrossings_le_of_hasInside h' fun r r' hr =>
    (hL r' r (L.positions.mem_iff_mem.1 hr)).symm)

end Links

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The number of crossings of a marked tangle diagram, counted by its tensor factors. -/
theorem sum_isLeft_kind (D : MarkedCode ε) :
    ∑ r : D.Position, (if (D.kind r).isLeft then 1 else 0 : ZMod 2) = D.code.numCrossings := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

/-- The number of crossings of a marked link diagram, counted by its tensor factors. -/
theorem sum_isLeft_linkKind (m : LinkMarking X) :
    ∑ r : m.Position, (if (m.kind r).isLeft then 1 else 0 : ZMod 2) = X.1.numCrossings := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

variable {D₀ D D' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking Y}

/-- The closed diagram has the crossings of the inside and of the outside. -/
theorem ClosureDatum.numCrossings_eq (c : ClosureDatum D₀ D m) :
    (X.1.numCrossings : ZMod 2) = D₀.code.numCrossings + D.code.numCrossings := by
  have h : ∀ k, (mirrorKind k).isLeft = k.isLeft := by
    rintro (_ | _) <;> rfl
  rw [← sum_isLeft_linkKind m, ← c.factor.symm.sum_comp, Fintype.sum_sum_type, ← sum_isLeft_kind,
    ← sum_isLeft_kind]
  simp only [c.kind₀, c.kind₁, h]

/-- Two diagrams have equally many crossings modulo two if their closures have. -/
theorem numCrossings_add_eq_zero (c : ClosureDatum D₀ D m) (c' : ClosureDatum D₀ D' m')
    (h : X.1.numCrossings = Y.1.numCrossings) :
    (D.code.numCrossings : ZMod 2) + D'.code.numCrossings = 0 := by
  have h1 := congrArg (Nat.cast (R := ZMod 2)) h
  rw [c.numCrossings_eq, c'.numCrossings_eq] at h1
  rw [add_left_cancel h1]
  exact CharTwo.add_self_eq_zero _

end FurtherTheorems.TangleCobordism
