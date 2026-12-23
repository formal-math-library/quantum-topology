import Canon.Lemmas.FusionTheory.WalkerWang.VisitSlots

/-!
# The loop's sense along its edges and the labels of junctions

A loop runs along or against the branching on each of its edges, in one of the two sheets; both
are seen alike from the visit that leaves across the edge and from the one that enters. A junction
then shows the old and the new label of its edge.

## Main results

* `FusionTheory.labels_of_visitMatrix_ne_zero`: the old and new labels at the two ends of a visit.
-/

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

/-- The label behind a string on an edge, the new one, shown by a junction: the upstream label
when the string runs along the branching, the downstream one when it runs against. -/
def junctionNew (along : Bool) (j : Σ a b c, T.V a b c) : M :=
  bif along then j.2.2.1 else j.2.1

/-- The label ahead of a string on an edge, the old one, shown by a junction. -/
def junctionOld (along : Bool) (j : Σ a b c, T.V a b c) : M :=
  bif along then j.2.1 else j.2.2.1

variable (T) in
/-- The junction of the string with the vacuum label on an edge labelled `x`. -/
def unitJunction (x : M) : Σ a b c, T.V a b c :=
  ⟨T.one, x, x, T.unitR x⟩

/-- The new label at a junction of the vacuum string. -/
theorem junctionNew_unitJunction (along : Bool) (x : M) :
    junctionNew along (T.unitJunction x) = x := by
  cases along <;> rfl

/-- The old label at a junction of the vacuum string. -/
theorem junctionOld_unitJunction (along : Bool) (x : M) :
    junctionOld along (T.unitJunction x) = x := by
  cases along <;> rfl

/-- Against the sense of a string new and old exchange. -/
theorem junctionNew_not (along : Bool) (j : Σ a b c, T.V a b c) :
    junctionNew (!along) j = junctionOld along j := by
  cases along <;> rfl

variable (Γ b L) in
/-- Whether the loop runs along the branching on the edge by which the visit at `x` comes in. -/
def entryAlong (x : Γ.SidePoint L.mid L.corner) : Bool :=
  !decide (b.1 (Γ.edge x.1) = x.1)

variable (Γ b L) in
/-- Whether the loop runs along the branching on the edge by which the visit at `x` goes out. -/
noncomputable def exitAlong (x : Γ.SidePoint L.mid L.corner) : Bool :=
  decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1)

omit [DecidableEq E] in
/-- The two ends of an edge of a loop see the same sense. -/
theorem exitAlong_eq_entryAlong_nextEntry {x : Γ.SidePoint L.mid L.corner} (hx0 : x.2.1 = false) :
    exitAlong Γ b L x = entryAlong Γ b L (L.nextEntry x) := by
  unfold exitAlong entryAlong
  rw [L.nextEntry_dart hx0, Γ.edge_flip_apply]
  by_cases h : b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1
  · rw [decide_eq_true h, decide_eq_false]
    · rfl
    · rw [h]
      exact (Γ.flip_ne _).symm
  · rw [decide_eq_false h, decide_eq_true (b.2.dir_edge_eq_flip h)]
    rfl

omit [DecidableEq D] [DecidableEq E] in
/-- The point across from a point is in the same sheet on the middle of an edge. -/
theorem sheet_joinPoint_of_mid {mid : E → Bool → ℕ} {corner : D → ℕ} :
    ∀ {x : Γ.SidePoint mid corner}, x.2.1 = false → (joinPoint x).2.2.1 = x.2.2.1
  | ⟨_, true, _, _⟩, h => by simp at h
  | ⟨_, false, _, _⟩, _ => rfl

omit [DecidableEq E] in
/-- The two ends of an edge of a loop see the same sheet. -/
theorem sheet_nextEntry {x : Γ.SidePoint L.mid L.corner} (hx0 : x.2.1 = false) :
    (L.nextEntry x).2.2.1 = (L.exitPoint x).2.2.1 := by
  rw [← L.joinPoint_exitPoint hx0, sheet_joinPoint_of_mid (L.exitPoint_side hx0)]

variable (hΓ : Γ.IsTrivalent) {B : T.Braiding}
include hΓ

omit [DecidableEq E] in
/-- The labels of a non-zero entry of a visit: at both ends the junction shows the old label in
the old state and the new one in the new state. -/
theorem labels_of_visitMatrix_ne_zero {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {s : M} {y' y j' j : Σ a b c, T.V a b c}
    (h : T.visitMatrix B Γ b L s x (y', j') (y, j) ≠ 0) :
    (j.1 = s ∧ stateLabel Γ b.1 y x.1 = junctionOld (entryAlong Γ b L x) j ∧
      stateLabel Γ b.1 y' x.1 = junctionNew (entryAlong Γ b L x) j) ∧
    (j'.1 = s ∧ stateLabel Γ b.1 y' (L.exitPoint x).1 = junctionNew (exitAlong Γ b L x) j' ∧
      stateLabel Γ b.1 y (L.exitPoint x).1 = junctionOld (exitAlong Γ b L x) j') := by
  obtain ⟨⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, -⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 h
  refine ⟨⟨e1, ?_, ?_⟩, ⟨f1, ?_, ?_⟩⟩
  · rw [e2]; unfold junctionOld entryAlong
    by_cases ho : b.1 (Γ.edge x.1) = x.1 <;> simp [ho]
  · rw [e3]; unfold junctionNew entryAlong
    by_cases ho : b.1 (Γ.edge x.1) = x.1 <;> simp [ho]
  · rw [f2]; unfold junctionNew exitAlong
    by_cases ho : b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1 <;> simp [ho]
  · rw [f3]; unfold junctionOld exitAlong
    by_cases ho : b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1 <;> simp [ho]

end FusionTheory
