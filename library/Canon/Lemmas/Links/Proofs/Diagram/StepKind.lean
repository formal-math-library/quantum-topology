import Canon.Lemmas.Links.Proofs.Diagram.LabelledStep

/-!
# Kinds of steps of movies of labelled link diagrams: the two versions agree

`Diagram.PD.StepKind` and `Published.LinkMovie.StepKind` both list the kinds of the steps of a movie
of link diagrams with labelled components: Reidemeister moves, the birth and the death of a circle,
and the saddles, which merge two components or split one. Both record the labels of the components
that merge or split. The second one also records the label of a circle that is born or dies. This
label can be read off from the two diagrams of the step, so a step has a kind of the first sort and
a kind of the second sort, which determine each other.

## Main results

* `Published.Links.StepKind.kindEquiv`: a kind of the second sort is a kind of the first sort with
  the label of the circle, if one is born or dies.
* `Published.Links.StepKind.exists_isLabelledStep_iff_existsUnique`: the steps of a kind of the first
  sort are the steps of exactly one of the kinds of the second sort over it.
-/

open Diagram Diagram.PD

namespace Published.Links.StepKind

open LinkDiagram LinkMovie LabelledDiagram LabelledStep

variable {ι : Type*}

/-- The label of the circle that is born or dies in the steps of a kind. -/
def circle : LinkMovie.StepKind ι → Option ι
  | .birth i => some i
  | .death i => some i
  | _ => none

/-- **The two notions of a kind of steps agree** up to the label of one circle: a
`Published.LinkMovie.StepKind` is a `Diagram.PD.StepKind` together with a label for the circle that
is born or dies, if there is one. -/
def kindEquiv : LinkMovie.StepKind ι ≃
    {p : PD.StepKind ι × Option ι // p.2.isSome ↔ p.1 = .birth ∨ p.1 = .death} where
  toFun k := ⟨(kind k, circle k), by cases k <;> simp [kind, circle]⟩
  invFun
    | ⟨(.chain, _), _⟩ => .moves
    | ⟨(.birth, o), h⟩ => .birth (o.get (h.2 (.inl rfl)))
    | ⟨(.death, o), h⟩ => .death (o.get (h.2 (.inr rfl)))
    | ⟨(.merge i j, _), _⟩ => .merge i j
    | ⟨(.split i j, _), _⟩ => .split i j
  left_inv k := by cases k <;> rfl
  right_inv := by
    rintro ⟨⟨κ, o⟩, h⟩
    cases κ <;> cases o <;> simp [kind, circle] at h ⊢

/-- The label of a circle that is born is determined by the two diagrams. -/
theorem isBirth_unique {i j : ι} {X Y : Labelled ι} (hi : IsBirth i X Y) (hj : IsBirth j X Y) :
    i = j := by
  have h : i ∈ insert j (circleLabels X) := (hj.2.1.symm.trans hi.2.1) ▸ Set.mem_insert _ _
  exact h.resolve_right fun ⟨l, h⟩ => hi.1 ⟨_, h⟩

/-- Two labelled diagrams determine the label of the circle that is born or dies: a step between them
of a given kind `Diagram.PD.StepKind` has only one kind `Published.LinkMovie.StepKind`. -/
theorem eq_of_isStep {k k' : LinkMovie.StepKind ι} {X Y : Labelled ι} (hk : kind k = kind k')
    (h : IsStep k X Y) (h' : IsStep k' X Y) : k = k' := by
  cases k <;> cases k' <;> simp only [kind, reduceCtorEq] at hk
  · rfl
  · exact congrArg _ (isBirth_unique h h')
  · exact congrArg _ (isBirth_unique h h')
  · injection hk with h₁ h₂
    rw [h₁, h₂]
  · injection hk with h₁ h₂
    rw [h₁, h₂]

/-- **The kinds of the steps of a movie agree**: two labelled diagrams are, up to relabellings of
their codes, related by a step of the kind `κ : Diagram.PD.StepKind ι` exactly when they are related
by a step of a kind `k : Published.LinkMovie.StepKind ι` over `κ`, and then `k` is unique. -/
theorem exists_isLabelledStep_iff_existsUnique {κ : PD.StepKind ι} {X Y : LabelledCode ι} :
    (∃ X₁ Y₁, (equiv X₁).Iso (equiv X) ∧ IsLabelledStep κ X₁ Y₁ ∧ (equiv Y₁).Iso (equiv Y)) ↔
      ∃! k, kind k = κ ∧ IsStep k (equiv X) (equiv Y) := by
  rw [exists_isLabelledStep_iff]
  refine ⟨fun ⟨k, hk, h⟩ => ⟨k, ⟨hk, h⟩, fun k' ⟨hk', h'⟩ => eq_of_isStep (hk'.trans hk.symm) h' h⟩,
    fun h => h.exists⟩

end Published.Links.StepKind
