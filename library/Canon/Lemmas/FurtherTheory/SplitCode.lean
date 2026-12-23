/-
Split sums of codes.
-/
import Canon.Lemmas.Diagram.ConnectSumArcs
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Split sums of codes

The split sum of two codes has the crossings of both, side by side, and no arc between them.

## Main definitions

* `FurtherTheory.Sawollek.splitCode`: the split sum of two codes.

## Main results

* `FurtherTheory.Sawollek.isPlanarPairing_splitEdge`: Euler's formula for it.
-/

open Diagram

namespace FurtherTheory.Sawollek

variable {D₁ D₂ : PD}

variable (D₁ D₂) in
/-- The arcs of a split sum, on the darts at the crossings of the two codes side by side. -/
def splitEdge (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) :
    Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4 :=
  PD.sumDart D₁ D₂ (Sum.map D₁.edge D₂.edge ((PD.sumDart D₁ D₂).symm d))

/-- The arcs of a split sum are pairs. -/
theorem splitEdge_splitEdge (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) :
    splitEdge D₁ D₂ (splitEdge D₁ D₂ d) = d := by
  obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
  cases x <;> simp [splitEdge, PD.edge_edge]

/-- The two ends of an arc of a split sum differ. -/
theorem splitEdge_ne (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) :
    splitEdge D₁ D₂ d ≠ d := by
  obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
  cases x <;> simp [splitEdge, PD.edge_ne]

variable (D₁ D₂) in
/-- Euler's formula for a split sum. -/
theorem isPlanarPairing_splitEdge : IsPlanarPairing (splitEdge D₁ D₂) := by
  refine ⟨splitEdge_splitEdge, faceCount_eq_of_flows _ _ splitEdge_ne fun z hz hc => ?_⟩
  obtain ⟨g₁, hg₁, hz₁⟩ := exists_flow_potential D₁.edge D₁.edge_edge D₁.edge_ne
    ((isPlanarPairing_iff D₁.edge_edge).1 D₁.planar.out)
    (fun d => z (PD.sumDart D₁ D₂ (.inl d)))
    (fun d => by simpa [splitEdge] using hz (PD.sumDart D₁ D₂ (.inl d)))
    (fun c => hc (Fin.castAdd _ c))
  obtain ⟨g₂, hg₂, hz₂⟩ := exists_flow_potential D₂.edge D₂.edge_edge D₂.edge_ne
    ((isPlanarPairing_iff D₂.edge_edge).1 D₂.planar.out)
    (fun d => z (PD.sumDart D₁ D₂ (.inr d)))
    (fun d => by simpa [splitEdge] using hz (PD.sumDart D₁ D₂ (.inr d)))
    (fun c => hc (Fin.natAdd _ c))
  refine ⟨fun d => Sum.elim g₁ g₂ ((PD.sumDart D₁ D₂).symm d), fun d => ?_, fun d => ?_⟩
  · beta_reduce
    obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
    rw [PD.sumDart_symm_add]
    cases x with
    | inl d => simpa [splitEdge] using hg₁ d
    | inr d => simpa [splitEdge] using hg₂ d
  · beta_reduce
    obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
    cases x with
    | inl d => simpa [splitEdge] using hz₁ d
    | inr d => simpa [splitEdge] using hz₂ d

variable (D₁ D₂) in
/-- Two codes side by side, with no arc between them. -/
abbrev splitCode : PD where
  numCrossings := D₁.numCrossings + D₂.numCrossings
  edge := splitEdge D₁ D₂
  edge_edge := splitEdge_splitEdge
  edge_ne := splitEdge_ne
  isOver d := Sum.elim D₁.isOver D₂.isOver ((PD.sumDart D₁ D₂).symm d)
  isOver_rot c i := by
    rw [PD.sumDart_symm_add]
    rcases (PD.sumDart D₁ D₂).symm (c, i) with d | d
    · exact D₁.isOver_rot d.1 d.2
    · exact D₂.isOver_rot d.1 d.2
  loops := D₁.loops + D₂.loops
  planar := ⟨isPlanarPairing_splitEdge D₁ D₂⟩

/-- A crossing of the first summand. -/
def inlCrossing (c : D₁.Crossing) : (splitCode D₁ D₂).Crossing := Fin.castAdd D₂.numCrossings c

/-- A crossing of the second summand. -/
def inrCrossing (c : D₂.Crossing) : (splitCode D₁ D₂).Crossing := Fin.natAdd D₁.numCrossings c

/-- A dart of the first summand. -/
def inlDart (d : D₁.Dart) : (splitCode D₁ D₂).Dart := (inlCrossing d.1, d.2)

/-- A dart of the second summand. -/
def inrDart (d : D₂.Dart) : (splitCode D₁ D₂).Dart := (inrCrossing d.1, d.2)

/-- Different darts of the first summand stay different. -/
theorem inlDart_injective : Function.Injective (inlDart (D₁ := D₁) (D₂ := D₂)) :=
  fun _ _ h => Sum.inl_injective ((PD.sumDart D₁ D₂).injective h)

/-- Different darts of the second summand stay different. -/
theorem inrDart_injective : Function.Injective (inrDart (D₁ := D₁) (D₂ := D₂)) :=
  fun _ _ h => Sum.inr_injective ((PD.sumDart D₁ D₂).injective h)

/-- The darts of the two summands differ. -/
theorem inlDart_ne_inrDart (d : D₁.Dart) (d' : D₂.Dart) :
    inlDart (D₂ := D₂) d ≠ inrDart d' :=
  fun h => Sum.inl_ne_inr ((PD.sumDart D₁ D₂).injective h)

/-- An arc of the first summand. -/
theorem edge_inlDart (d : D₁.Dart) :
    (splitCode D₁ D₂).edge (inlDart d) = inlDart (D₁.edge d) := by
  show splitEdge D₁ D₂ (PD.sumDart D₁ D₂ (.inl d)) = _
  rw [splitEdge, Equiv.symm_apply_apply]
  rfl

/-- An arc of the second summand. -/
theorem edge_inrDart (d : D₂.Dart) :
    (splitCode D₁ D₂).edge (inrDart d) = inrDart (D₂.edge d) := by
  show splitEdge D₁ D₂ (PD.sumDart D₁ D₂ (.inr d)) = _
  rw [splitEdge, Equiv.symm_apply_apply]
  rfl

/-- The labels of the first summand. -/
theorem isOver_inlDart (d : D₁.Dart) : (splitCode D₁ D₂).isOver (inlDart d) = D₁.isOver d :=
  congrArg (Sum.elim D₁.isOver D₂.isOver) (PD.sumDart_symm_castAdd D₁ D₂ d.1 d.2)

/-- The labels of the second summand. -/
theorem isOver_inrDart (d : D₂.Dart) : (splitCode D₁ D₂).isOver (inrDart d) = D₂.isOver d :=
  congrArg (Sum.elim D₁.isOver D₂.isOver) (PD.sumDart_symm_natAdd D₁ D₂ d.1 d.2)

/-- The value at a dart of the first summand. -/
theorem elim_inlDart {α : Type*} (f : D₁.Dart → α) (g : D₂.Dart → α) (d : D₁.Dart) :
    Sum.elim f g ((PD.sumDart D₁ D₂).symm (inlDart d)) = f d :=
  congrArg (Sum.elim f g) ((PD.sumDart D₁ D₂).symm_apply_apply (Sum.inl d))

/-- The value at a dart of the second summand. -/
theorem elim_inrDart {α : Type*} (f : D₁.Dart → α) (g : D₂.Dart → α) (d : D₂.Dart) :
    Sum.elim f g ((PD.sumDart D₁ D₂).symm (inrDart d)) = g d :=
  congrArg (Sum.elim f g) ((PD.sumDart D₁ D₂).symm_apply_apply (Sum.inr d))

/-- Every dart of a split sum lies in one of the summands. -/
theorem exists_inlDart_or_inrDart (d : (splitCode D₁ D₂).Dart) :
    (∃ e, d = inlDart e) ∨ ∃ e, d = inrDart e := by
  obtain ⟨e | e, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
  · exact .inl ⟨e, rfl⟩
  · exact .inr ⟨e, rfl⟩

end FurtherTheory.Sawollek
