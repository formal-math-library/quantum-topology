import Canon.Lemmas.Grid.ValidLabelling
import Canon.Published3.Grid.LabelledMoves

/-!
# Grid moves of labelled diagrams

The proofs about grid diagrams label the columns by any function to `Fin l`.  An official labelled
diagram has the same label on all columns of one component of the link.  The moves of the proofs
respect this condition, and for labelled diagrams that satisfy it they are the official moves.

## Main results

* `isLabelledCyclicPermutation_iff`, `isLabelledCommutation_iff`, `isLabelledStabilization_iff`: the
  three kinds of moves.
* `lMove_iff`: a single move.
* `lMoveEquiv_iff`: finite sequences of moves.
-/

namespace Published3.Links.LabelledMoves

open Grid Grid.Diagram

variable {n m l : ℕ}

/-- **Cyclic permutations** of labelled diagrams agree. -/
theorem isLabelledCyclicPermutation_iff (D D' : LabelledGridDiagram (Fin l) n) :
    D.toDiagram.IsLabelledCyclicPermutation D.label D'.toDiagram D'.label ↔
      D.IsCyclicPermutation D' := by
  refine exists_congr fun a => exists_congr fun b => ?_
  have : NeZero n := ⟨fun h => by subst h; exact a.elim0⟩
  simp only [finCycle_apply]

/-- **Commutations** of labelled diagrams agree. -/
theorem isLabelledCommutation_iff (D D' : LabelledGridDiagram (Fin l) n) :
    D.toDiagram.IsLabelledCommutation D.label D'.toDiagram D'.label ↔ D.IsCommutation D' := by
  refine or_congr (exists_congr fun i => exists_congr fun j => ?_)
    (exists_congr fun i => exists_congr fun j => by rw [funext_iff])
  rw [(Equiv.swap i j).surjective.forall]
  simp only [Equiv.swap_apply_self]

/-- **Stabilizations** of labelled diagrams agree. -/
theorem isLabelledStabilization_iff (D : LabelledGridDiagram (Fin l) n)
    (D' : LabelledGridDiagram (Fin l) (n + 1)) :
    D.toDiagram.IsLabelledStabilization D.label D'.toDiagram D'.label ↔
      D.IsRestrictedStabilization D' := by
  have hc : ∀ c j, D.O c = j ∨ D.X c = j → D.label (D.O.symm j) = D.label c := by
    rintro c _ (rfl | rfl)
    · rw [Equiv.symm_apply_apply]
    · refine D.label_eq _ _ ?_
      rw [← D.comp_X_symm, Equiv.symm_apply_apply]
  have hp : ∀ (p : Fin (n + 1)) (c : Fin n), (p = c.castSucc ∨ p = c.succ) ↔
      ((p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p) := by
    intro p c
    simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  constructor
  · rintro ⟨j, p, rO, rX, hr, ⟨c, hcj, hpc⟩, hO, hX, hOp, hXp, hl, hlp⟩
    exact ⟨j, c, p, rO, rX, hcj, (hp p c).2 hpc, hr, fun i => ⟨hO i, hX i, hl i⟩, hOp, hXp,
      hlp.trans (hc c j hcj)⟩
  · rintro ⟨j, c, p, rO, rX, hcj, hpc, hr, h, hOp, hXp, hlp⟩
    exact ⟨j, p, rO, rX, hr, ⟨c, hcj, (hp p c).1 hpc⟩, fun i => (h i).1, fun i => (h i).2.1, hOp,
      hXp, fun i => (h i).2.2, hlp.trans (hc c j hcj).symm⟩

/-- A labelled diagram of the proofs whose labels are the same on all columns of a component, as an
official one. -/
def toLabelled (D : (n : ℕ) × Diagram n × (Fin n → Fin l))
    (h : ∀ i j, D.2.1.comp i = D.2.1.comp j → D.2.2 i = D.2.2 j) :
    LabelledGridDiagram (Fin l) D.1 :=
  ⟨D.2.1, D.2.2, h⟩

/-- A move keeps the condition that the columns of a component have the same label. -/
theorem label_eq_of_lMove {D D' : (n : ℕ) × Diagram n × (Fin n → Fin l)} (h : LMove l D D')
    (hD : ∀ i j, D.2.1.comp i = D.2.1.comp j → D.2.2 i = D.2.2 j) :
    ∀ i j, D'.2.1.comp i = D'.2.1.comp j → D'.2.2 i = D'.2.2 j := by
  rcases h with ⟨n, G, G', lab, lab', rfl, rfl, h | h⟩ | ⟨n, G, G', lab, lab', h, h' | h'⟩
  · obtain ⟨a, b, hO, hX, hl⟩ := h
    intro i j hij
    exact (hl i).trans ((hD _ _ ((comp_eq_comp_iff_of_mul_mul hO hX i j).1 hij)).trans (hl j).symm)
  · rcases h with ⟨a, b, -, -, -, hO, hX, hl⟩ | ⟨a, b, -, -, -, hO, hX, hl⟩
    · have hl' : ∀ i, lab' i = lab (Equiv.swap a b i) := fun i => by
        rw [← hl, Equiv.swap_apply_self]
      intro i j hij
      have h1 := (comp_eq_comp_iff_of_mul_mul (G := G) (α := 1) (by rw [one_mul, hO])
        (by rw [one_mul, hX]) i j).1 hij
      exact (hl' i).trans ((hD _ _ h1).trans (hl' j).symm)
    · intro i j hij
      have h1 := (comp_eq_comp_iff_of_mul_mul (G := G) (β := 1) (by rw [mul_one, hO])
        (by rw [mul_one, hX]) i j).1 hij
      exact (congrFun hl i).trans ((hD _ _ h1).trans (congrFun hl j).symm)
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨j, p, rO, rX, -, -, hO, hX, hOp, hXp, hl, hlp⟩ := h
    obtain ⟨ε, hε⟩ := exists_equiv_component_of_splitRow p j rO rX
      (fun r => if r < j then r.castSucc else r.succ) hO hX hOp hXp
    -- every column of the new diagram has the label and the component of an old one
    have key : ∀ x : Fin (n + 1), ∃ i, G'.comp x = G'.comp (p.succAbove i) ∧ lab' x = lab i := by
      intro x
      rcases eq_or_ne x p with rfl | hx
      · exact ⟨_, comp_new_of_splitRow hO hXp, hlp⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
        exact ⟨i, rfl, hl i⟩
    intro x y hxy
    obtain ⟨i, hi, hi'⟩ := key x
    obtain ⟨k, hk, hk'⟩ := key y
    refine hi'.trans (Eq.trans (hD i k (ε.injective ?_)) hk'.symm)
    rw [hε, hε, ← hi, ← hk]
    exact hxy
  · obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨j, p, rO, rX, -, -, hO, hX, hOp, hXp, hl, -⟩ := h
    obtain ⟨ε, hε⟩ := exists_equiv_component_of_splitRow p j rO rX
      (fun r => if r < j then r.castSucc else r.succ) hO hX hOp hXp
    intro i k hik
    refine (hl i).symm.trans ((hD _ _ ?_).trans (hl k))
    exact (hε i).symm.trans ((congrArg ε hik).trans (hε k))

/-- **A single move** of labelled diagrams. -/
theorem lMove_iff (D : LabelledGridDiagram (Fin l) n) (D' : LabelledGridDiagram (Fin l) m) :
    LMove l ⟨n, D.toDiagram, D.label⟩ ⟨m, D'.toDiagram, D'.label⟩ ↔ D.Move D' := by
  constructor
  · rintro (⟨k, G, G', lab, lab', h₁, h₂, h⟩ | ⟨k, G, G', lab, lab', h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
    · cases h₁
      cases h₂
      exact h.elim (fun h => .cyclicPermutation ((isLabelledCyclicPermutation_iff D D').1 h))
        fun h => .commutation ((isLabelledCommutation_iff D D').1 h)
    · cases h₁
      cases h₂
      exact .stabilization ((isLabelledStabilization_iff D D').1 h)
    · cases h₁
      cases h₂
      exact .destabilization ((isLabelledStabilization_iff D' D).1 h)
  · rintro (h | h | h | h)
    · exact Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inl ((isLabelledCyclicPermutation_iff _ _).2 h)⟩
    · exact Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inr ((isLabelledCommutation_iff _ _).2 h)⟩
    · exact Or.inr ⟨_, _, _, _, _, (isLabelledStabilization_iff _ _).2 h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨_, _, _, _, _, (isLabelledStabilization_iff _ _).2 h, Or.inr ⟨rfl, rfl⟩⟩

/-- **Finite sequences of moves.**  Two labelled diagrams are connected by the moves of the proofs
exactly if they are connected by the official moves. -/
theorem lMoveEquiv_iff (D : LabelledGridDiagram (Fin l) n) (D' : LabelledGridDiagram (Fin l) m) :
    D.toDiagram.LMoveEquiv D.label D'.toDiagram D'.label ↔ D.Equivalent D' := by
  constructor
  · suffices key : ∀ E, Relation.ReflTransGen (LMove l) ⟨n, D.toDiagram, D.label⟩ E → ∀ hE,
        Relation.ReflTransGen (fun E E' : (k : ℕ) × LabelledGridDiagram (Fin l) k => E.2.Move E'.2)
          ⟨n, D⟩ ⟨E.1, toLabelled E hE⟩ from fun h => key _ h D'.label_eq
    intro E h
    induction h with
    | refl => exact fun _ => .refl
    | tail _ h ih =>
      intro hE
      exact .tail (ih (label_eq_of_lMove h.symm hE)) ((lMove_iff (toLabelled _ _) _).1 h)
  · suffices key : ∀ E : (k : ℕ) × LabelledGridDiagram (Fin l) k, Relation.ReflTransGen
        (fun E E' : (k : ℕ) × LabelledGridDiagram (Fin l) k => E.2.Move E'.2) ⟨n, D⟩ E →
        Relation.ReflTransGen (LMove l) ⟨n, D.toDiagram, D.label⟩
          ⟨E.1, E.2.toDiagram, E.2.label⟩ from key _
    intro E h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ((lMove_iff _ _).2 h)

end Published3.Links.LabelledMoves
