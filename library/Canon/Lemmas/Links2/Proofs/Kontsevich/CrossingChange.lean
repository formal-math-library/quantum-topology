import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.CrossingKinds
import Canon.Published2.ParenthesizedDiagram.CrossingChange

/-!
# Diagrams with prescribed kinds of crossings

`SkeinStructure.LoopExpansion.withPos D b` is the diagram `D` with the kind of the crossing of every
level `j` set to `b j`.  It comes from `D` by the official crossing changes at the levels whose
crossings are of the other kind.

## Main results

* `Published2.Links.CrossingChange.withPos_eq_changeCrossings_iff`: the levels that have to be
  changed.
* `Published2.Links.CrossingChange.exists_withPos_eq_changeCrossings` and
  `Published2.Links.CrossingChange.exists_changeCrossings_eq_withPos`: the diagrams got in the two
  ways are the same.
-/

open Kontsevich SkeinStructure.LoopExpansion Published2.ParenthesizedDiagram

namespace Published2.Links.CrossingChange

/-- To set the kind of the crossing of a level to `b` means to change the crossing if it is of the
other kind. -/
theorem shapeWithPos_eq_ite_iff (b : Bool) (l : Level.Shape) (p : Prop) [Decidable p] :
    shapeWithPos b l = (if p then changeShape l else l) ↔
      ∀ positive t i hi, l = .crossing positive t i (hi := hi) → (p ↔ positive ≠ b) := by
  have hinj {c c' : Bool} {m m' : Level.Marked} :
      @Eq Level.Shape (Sum.inl (c, m)) (Sum.inl (c', m')) ↔ c = c' ∧ m = m' :=
    Sum.inl.inj_iff.trans Prod.mk_inj
  cases l with
  | @crossing positive t i hi =>
    refine Iff.trans ?_ (b := p ↔ positive ≠ b)
      ⟨fun h _ _ _ _ e => (hinj.1 e).1 ▸ h, fun h => h positive t i hi rfl⟩
    by_cases hp : p <;> cases b <;> cases positive <;>
      simp [shapeWithPos, changeShape, hp, hinj]
  | _ => exact iff_of_true (ite_self _).symm fun _ _ _ _ e => nomatch e

/-- The same for a level with the words of signs on its cuts. -/
theorem levelWithPos_eq_ite_iff (b : Bool) (l : Level) (p : Prop) [Decidable p] :
    levelWithPos b l = (if p then changeLevel l else l) ↔
      ∀ positive t i hi, l.shape = .crossing positive t i (hi := hi) → (p ↔ positive ≠ b) := by
  rw [← shapeWithPos_eq_ite_iff]
  cases l
  split_ifs <;> simp [levelWithPos, changeLevel]

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- **Kinds of crossings and crossing changes.**  The diagram in which the crossing of every level
`j` is of the kind `b j` is the diagram `D` with the crossings of the levels in `S` changed exactly
when `S` contains those levels with a crossing in `D` that are of the other kind, and no other level
with a crossing. -/
theorem withPos_eq_changeCrossings_iff (b : ℕ → Bool) (S : Finset ℕ) :
    withPos D b = changeCrossings D S ↔
      ∀ (j : ℕ) (hj : j < D.slices.length) (positive t i hi),
        D.slices[j].shape = .crossing positive t i (hi := hi) → (j ∈ S ↔ positive ≠ b j) := by
  have hext : withPos D b = changeCrossings D S ↔
      (withPos D b).slices = (changeCrossings D S).slices :=
    ⟨congrArg _, fun h => (ParenthesizedDiagram.mk.injEq ..).mpr ⟨h, rfl⟩⟩
  rw [hext, List.ext_getElem_iff]
  simp [withPos, changeCrossings, levelWithPos_eq_ite_iff]

/-- The kinds of the crossings of a diagram, numbered by their levels. -/
theorem exists_kind : ∃ κ : ℕ → Bool, ∀ (j : ℕ) (hj : j < D.slices.length) (positive t i hi),
    D.slices[j].shape = .crossing positive t i (hi := hi) → κ j = positive :=
  ⟨fun j => (D.slices[j]?.map fun l => Sum.elim Prod.fst (fun _ => true) l.shape).getD true,
    fun j hj positive t i hi h => by simp [hj, h]⟩

/-- Every diagram with prescribed kinds of crossings comes from crossing changes. -/
theorem exists_withPos_eq_changeCrossings (b : ℕ → Bool) :
    ∃ S : Finset ℕ, withPos D b = changeCrossings D S := by
  obtain ⟨κ, hκ⟩ := exists_kind D
  refine ⟨(Finset.range D.slices.length).filter fun j => κ j ≠ b j,
    (withPos_eq_changeCrossings_iff D b _).2 fun j hj positive t i hi h => ?_⟩
  simp [hj, hκ j hj positive t i hi h]

/-- Every diagram that comes from crossing changes is one with prescribed kinds of crossings. -/
theorem exists_changeCrossings_eq_withPos (S : Finset ℕ) :
    ∃ b : ℕ → Bool, changeCrossings D S = withPos D b := by
  obtain ⟨κ, hκ⟩ := exists_kind D
  refine ⟨fun j => κ j ^^ decide (j ∈ S),
    ((withPos_eq_changeCrossings_iff D _ S).2 fun j hj positive t i hi h => ?_).symm⟩
  rw [hκ j hj positive t i hi h]
  cases positive <;> simp

end Published2.Links.CrossingChange
