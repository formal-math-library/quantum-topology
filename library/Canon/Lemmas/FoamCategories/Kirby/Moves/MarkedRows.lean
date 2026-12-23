/-
Junctions with one turnback more or less at one point.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerSteps

/-!
# Junctions through a changed multiplicity

A junction that only changes the multiplicity at one point is one turnback there.  So a junction
may be passed through a row that differs from its lower or its upper row at one point: this adds
nothing if the changed multiplicity is that of the other row, and a small circle or a gap between
two turnbacks if both rows agree at the point.  When a segment of a layer gains two parallels
while the multiplicity beyond one of its ends differs from that beyond the other, its block only
moves.

## Main results

* `FoamCat.rowWord_set`: one turnback.
* `FoamCat.rowWord_through`: a junction through another row.
* `FoamCat.wordMove_block_below`, `FoamCat.wordMove_block_above`: a
  changed segment with another multiplicity beyond one of its ends.
-/

open BarNatan Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r a : ℕ}

/-- A junction of equal rows is straight. -/
theorem rowWord_self (w : List (TangleStrand r)) (A : List ℕ) : rowWord a w A A = [] :=
  junctionWord_eq_nil _ _ _ fun _ hz => eq_of_mem_zip_zip hz

/-- **A junction that changes one multiplicity** is one turnback. -/
theorem rowWord_set : ∀ {w : List (TangleStrand r)} {A : List ℕ} {P b : ℕ} {x : TangleStrand r},
    w[P]? = some x → A[P]? = some b →
    rowWord a w A (A.set P (b + 2)) = [.cup ((A.take P).sum + turnbackPlace a x b (b + 2))] ∧
      rowWord a w (A.set P (b + 2)) A = [.cap ((A.take P).sum + turnbackPlace a x b (b + 2))]
  | y :: w, B :: A, 0, b, x, hx, hA => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hA
    subst y B
    simp [rowWord_cons, rowWord_self, slotWord, turnback, turnbackPlace,
      show b ≠ b + 2 + 2 by omega]
  | y :: w, B :: A, P + 1, b, x, hx, hA => by
    obtain ⟨h₁, h₂⟩ := rowWord_set (w := w) (A := A) (P := P) (by simpa using hx)
      (by simpa using hA)
    simp [rowWord_cons, h₁, h₂, slotWord, turnback, Nat.add_assoc]
  | [], _, _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, _, _, hA => by simp at hA

/-- **A junction through another row**, equal at each point to the row below or above. -/
theorem rowWord_through : ∀ {w : List (TangleStrand r)} {A B C : List ℕ}, IsTurnRow a w A B →
    IsTurnRow a w B C → (∀ i : ℕ, A[i]? = B[i]? ∨ B[i]? = C[i]?) →
    WordMove A.sum (rowWord a w A B ++ rowWord a w B C) (rowWord a w A C) := by
  intro w A B C h h' e
  refine (rowWord_pairRow h h').trans (.of_eq ?_)
  induction w generalizing A B C with
  | nil =>
    match A, B, C, h, h' with
    | [], [], [], _, _ => rfl
  | cons x w ih =>
    match A, B, C, h, h' with
    | A :: As, B :: Bs, C :: Cs, h, h' =>
      rw [pairRow, rowWord_cons, ih h.2 h'.2 fun i => by simpa using e (i + 1)]
      congr 1
      have e0 := e 0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e0
      rcases e0 with rfl | rfl <;> simp [slotWord, turnback]

/-- The entries of a row paired with those of another one that is changed at one point. -/
theorem exists_set_iff {S A : List ℕ} {P v t X : ℕ} (hP : P < A.length) :
    (∃ i : ℕ, S[i]? = some t ∧ (A.set P v)[i]? = some X) ↔
      (S[P]? = some t ∧ X = v) ∨ ∃ i : ℕ, i ≠ P ∧ S[i]? = some t ∧ A[i]? = some X := by
  refine ⟨fun ⟨i, hi, hX⟩ => ?_, ?_⟩
  · rw [List.getElem?_set] at hX
    split_ifs at hX with h
    · subst h
      exact Or.inl ⟨hi, by simpa [eq_comm] using hX⟩
    · exact Or.inr ⟨i, Ne.symm h, hi, hX⟩
  · rintro (⟨h, rfl⟩ | ⟨i, hne, hi, hX⟩)
    · exact ⟨P, h, by simp [hP]⟩
    · exact ⟨i, hi, by rwa [List.getElem?_set_ne hne.symm]⟩

section Block

variable {l : TangleLayer r} {A A₁ C C₁ : List ℕ} {μ : ℕ → ℕ} {e e' : ℕ → List (TangleStrand r)}
  {b s P v j : ℕ} {σ : Segment r}

/-- **A changed segment with two outer multiplicities.**  Both outer multiplicities of the segment
agree, and one is changed. -/
theorem wordMove_of_isOuter (hab : a ≤ b) (hb : μ s = b)
    (hσ : (layerSegments l j)[s]? = some σ)
    (he : ∀ t < (layerSegments l j).length, (e t).length = μ t)
    (he' : ∀ t < (layerSegments l j).length, (e' t).length = Function.update μ s (b + 2) t)
    (hA : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A₁ ((bottomSlots l).map μ))
    (hC : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C₁)
    (hA' : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A₁
      ((bottomSlots l).map (Function.update μ s (b + 2))))
    (hC' : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C₁)
    (hv : v = b ∧ (∀ X, IsOuter l A C s X → X = b + 2) ∨
      v = b + 2 ∧ ∀ X, IsOuter l A C s X → X = b)
    (hp : ∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y)
    (hv' : IsOuter l A₁ C₁ s v) (hX : ∃ X, IsOuter l A₁ C₁ s X ∧ IsOuter l A C s X)
    (hold : ∀ t X, IsOuter l A₁ C₁ t X → (t = s ∧ X = v) ∨ IsOuter l A C t X)
    (hnew : ∀ t X, t ≠ s → IsOuter l A C t X → IsOuter l A₁ C₁ t X) :
    WordMove A₁.sum (blockWord a e l μ A₁ C₁)
      (blockWord a e' l (Function.update μ s (b + 2)) A₁ C₁) := by
  obtain ⟨X, hX, hX'⟩ := hX
  refine ((isStepWord_block (k := ℤ) l hab hb (List.getElem?_eq_some_iff.1 hσ).1 he he' hA hC hA'
    hC' (fun Y hY => ?_) (fun t Y hY => ?_)).2.2 ?_ ?_).1
  · rcases hold s Y hY with ⟨-, rfl⟩ | h
    · rcases hv with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    · rcases hv with ⟨-, h'⟩ | ⟨-, h'⟩ <;> have := h' Y h <;> omega
  · by_cases ht : t = s
    · subst ht
      exact ⟨v, hv', by rcases hv with ⟨h, -⟩ | ⟨h, -⟩ <;> omega⟩
    · obtain ⟨Z, hZ, hle⟩ := hp t Y ((hold t Y hY).resolve_left fun h => ht h.1)
      exact ⟨Z, hnew t Z ht hZ, hle⟩
  · rcases hv with ⟨rfl, -⟩ | ⟨-, h⟩
    exacts [hv', h X hX' ▸ hX]
  · rcases hv with ⟨-, h⟩ | ⟨rfl, -⟩
    exacts [h X hX' ▸ hX, hv']

/-- A segment has another end. -/
theorem exists_other_end (hσ : (layerSegments l j)[s]? = some σ) {E : ℕ × ℕ}
    (hE : (E.1 = j ∧ (bottomSlots l)[E.2]? = some s) ∨
      (E.1 = j + 1 ∧ (topSlots l)[E.2]? = some s)) :
    ∃ Q : ℕ × ℕ, Q ≠ E ∧ ((Q.1 = j ∧ (bottomSlots l)[Q.2]? = some s) ∨
      (Q.1 = j + 1 ∧ (topSlots l)[Q.2]? = some s)) := by
  obtain ⟨h, hne⟩ := isEnd_layerSegments hσ
  rcases (h E).2 hE with rfl | rfl
  · exact ⟨σ.head, hne.symm, (h _).1 (Or.inr rfl)⟩
  · exact ⟨σ.tail, hne, (h _).1 (Or.inl rfl)⟩

/-- **A changed segment with another multiplicity beyond a lower end.** -/
theorem wordMove_block_below (hab : a ≤ b) (hb : μ s = b)
    (hσ : (layerSegments l j)[s]? = some σ)
    (he : ∀ t < (layerSegments l j).length, (e t).length = μ t)
    (he' : ∀ t < (layerSegments l j).length, (e' t).length = Function.update μ s (b + 2) t)
    (hA : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) (A.set P v) ((bottomSlots l).map μ))
    (hC : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C)
    (hA' : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) (A.set P v)
      ((bottomSlots l).map (Function.update μ s (b + 2))))
    (hC' : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C)
    (hP : (bottomSlots l)[P]? = some s)
    (hv : v = b ∧ (∀ X, IsOuter l A C s X → X = b + 2) ∨
      v = b + 2 ∧ ∀ X, IsOuter l A C s X → X = b)
    (hp : ∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) :
    WordMove (A.set P v).sum (blockWord a e l μ (A.set P v) C)
      (blockWord a e' l (Function.update μ s (b + 2)) (A.set P v) C) := by
  have hlA : A.length = (bottomSlots l).length := by
    simpa using hA.length_eq.1.trans hA.length_eq.2.symm
  have hlC : C.length = (topSlots l).length := by
    simpa using hC.length_eq.2.trans hC.length_eq.1.symm
  have hPA : P < A.length := hlA ▸ (List.getElem?_eq_some_iff.1 hP).1
  have hset : ∀ t X, IsOuter l (A.set P v) C t X ↔ _ := fun t X =>
    (or_congr_left (exists_set_iff (v := v) (t := t) (X := X) hPA)).trans or_assoc
  refine wordMove_of_isOuter hab hb hσ he he' hA hC hA' hC' hv hp
    ((hset s v).2 (Or.inl ⟨hP, rfl⟩)) ?_ (fun t X h => ?_) ?_
  · obtain ⟨Q, hQ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := exists_other_end hσ (E := (j, P)) (Or.inl ⟨rfl, hP⟩)
    · have hX := List.getElem?_eq_getElem (hlA ▸ (List.getElem?_eq_some_iff.1 h₂).1)
      exact ⟨_, (hset s _).2 (Or.inr (Or.inl ⟨Q.2, fun h => hQ (Prod.ext h₁ h), h₂, hX⟩)),
        Or.inl ⟨Q.2, h₂, hX⟩⟩
    · have hX := List.getElem?_eq_getElem (hlC ▸ (List.getElem?_eq_some_iff.1 h₂).1)
      exact ⟨_, Or.inr ⟨Q.2, h₂, hX⟩, Or.inr ⟨Q.2, h₂, hX⟩⟩
  · rcases (hset t X).1 h with ⟨h, hX⟩ | ⟨i, -, h⟩ | h
    exacts [Or.inl ⟨Option.some_injective _ (h.symm.trans hP), hX⟩, Or.inr (Or.inl ⟨i, h⟩),
      Or.inr (Or.inr h)]
  · rintro t X ht (⟨i, hi, hX⟩ | h)
    exacts [(hset t X).2 (Or.inr (Or.inl ⟨i, fun h => ht (Option.some_injective _
      (hi.symm.trans (h ▸ hP))), hi, hX⟩)), Or.inr h]

/-- **A changed segment with another multiplicity beyond an upper end.** -/
theorem wordMove_block_above (hab : a ≤ b) (hb : μ s = b)
    (hσ : (layerSegments l j)[s]? = some σ)
    (he : ∀ t < (layerSegments l j).length, (e t).length = μ t)
    (he' : ∀ t < (layerSegments l j).length, (e' t).length = Function.update μ s (b + 2) t)
    (hA : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ))
    (hC : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) (C.set P v))
    (hA' : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A
      ((bottomSlots l).map (Function.update μ s (b + 2))))
    (hC' : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) (C.set P v))
    (hP : (topSlots l)[P]? = some s)
    (hv : v = b ∧ (∀ X, IsOuter l A C s X → X = b + 2) ∨
      v = b + 2 ∧ ∀ X, IsOuter l A C s X → X = b)
    (hp : ∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) :
    WordMove A.sum (blockWord a e l μ A (C.set P v))
      (blockWord a e' l (Function.update μ s (b + 2)) A (C.set P v)) := by
  have hlA : A.length = (bottomSlots l).length := by
    simpa using hA.length_eq.1.trans hA.length_eq.2.symm
  have hlC : C.length = (topSlots l).length := by
    simpa using hC.length_eq.2.trans hC.length_eq.1.symm
  have hPC : P < C.length := hlC ▸ (List.getElem?_eq_some_iff.1 hP).1
  have hset : ∀ t X, IsOuter l A (C.set P v) t X ↔ _ := fun t X =>
    or_congr_right (exists_set_iff (v := v) (t := t) (X := X) hPC)
  refine wordMove_of_isOuter hab hb hσ he he' hA hC hA' hC' hv hp
    ((hset s v).2 (Or.inr (Or.inl ⟨hP, rfl⟩))) ?_ (fun t X h => ?_) ?_
  · obtain ⟨Q, hQ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ :=
      exists_other_end hσ (E := (j + 1, P)) (Or.inr ⟨rfl, hP⟩)
    · have hX := List.getElem?_eq_getElem (hlA ▸ (List.getElem?_eq_some_iff.1 h₂).1)
      exact ⟨_, Or.inl ⟨Q.2, h₂, hX⟩, Or.inl ⟨Q.2, h₂, hX⟩⟩
    · have hX := List.getElem?_eq_getElem (hlC ▸ (List.getElem?_eq_some_iff.1 h₂).1)
      exact ⟨_, (hset s _).2 (Or.inr (Or.inr ⟨Q.2, fun h => hQ (Prod.ext h₁ h), h₂, hX⟩)),
        Or.inr ⟨Q.2, h₂, hX⟩⟩
  · rcases (hset t X).1 h with h | ⟨h, hX⟩ | ⟨i, -, h⟩
    exacts [Or.inr (Or.inl h), Or.inl ⟨Option.some_injective _ (h.symm.trans hP), hX⟩,
      Or.inr (Or.inr ⟨i, h⟩)]
  · rintro t X ht (h | ⟨i, hi, hX⟩)
    exacts [Or.inl h, (hset t X).2 (Or.inr (Or.inr ⟨i, fun h => ht (Option.some_injective _
      (hi.symm.trans (h ▸ hP))), hi, hX⟩))]

end Block

end FoamCat
