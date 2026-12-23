/-
A curve without crossings added to a marking.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code
import Mathlib.Tactic.FinCases

/-!
# A further curve without crossings

A marking may be read as one with a further curve that has no crossing.  Its value is multiplied by
the counit of the element of the colour of that curve.

## Main definitions and results

* `HandleCalculus.Marking.addCurve`.
* `HandleCalculus.Marking.value_addCurve`.
-/

open Function

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X : Type}

/-- The marking with a further curve of colour `c` that has no crossing. -/
def addCurve (M : Marking col X) (c : Fin 3) : Marking (fun i : Option I => i.elim c col) X where
  miss := M.miss
  curve x d := some (M.curve x d)
  time := M.time
  sign := M.sign
  col_curve x d h := M.col_curve x d h
  time_inj x y d hx hy hc ht := M.time_inj x y d hx hy (Option.some_injective _ hc) ht

/-- The further curve has no crossing. -/
theorem not_on_addCurve_none {M : Marking col X} {c : Fin 3} {x : X} :
    ¬(M.addCurve c).On x none := fun h => by cases h.2

/-- The other curves keep their crossings. -/
theorem on_addCurve_some {M : Marking col X} {c : Fin 3} {x : X} {i : I} :
    (M.addCurve c).On x (some i) ↔ M.On x i :=
  and_congr Iff.rfl (Option.some_injective _).eq_iff

variable [Finite X]

/-- The further curve has the empty list. -/
theorem curveList_addCurve_none (M : Marking col X) (c : Fin 3) :
    (M.addCurve c).curveList none = [] :=
  (eq_curveList List.Pairwise.nil fun x => by
    simpa using not_on_addCurve_none (M := M) (c := c) (x := x)).symm

/-- The other curves keep their lists. -/
theorem curveList_addCurve_some (M : Marking col X) (c : Fin 3) (i : I) :
    (M.addCurve c).curveList (some i) = M.curveList i :=
  (eq_curveList (M := M.addCurve c) (i := some i) (l := M.curveList i)
    (pairwise_curveList (M := M) (i := i))
    fun _ => mem_curveList.trans on_addCurve_some.symm).symm

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- A further curve of the first colour multiplies the value by the counit. -/
theorem value_addCurve_zero (M : Marking col X) :
    (M.addCurve 0).value P Q R ΛA ΛB ΛC =
      Coalgebra.counit (R := k) ΛA * M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let g : Fin 3 → ℕ := fun d => Fintype.card {i // col i = d}
  let e : ∀ d, Fin (g d) ≃ {i // col i = d} := fun d => (Fintype.equivFin _).symm
  let g' : Fin 3 → ℕ := ![g 0 + 1, g 1, g 2]
  let col' : Option I → Fin 3 := fun i => i.elim 0 col
  let e0 : Fin (g 0 + 1) ≃ {i // col' i = 0} :=
    ((finSuccEquiv _).trans (e 0).optionCongr).trans
      { toFun := fun o => o.elim ⟨none, rfl⟩ fun i => ⟨some i.1, i.2⟩
        invFun := fun i => match i with
          | ⟨none, _⟩ => none
          | ⟨some i, h⟩ => some ⟨i, h⟩
        left_inv := fun o => by rcases o with _ | ⟨i, h⟩ <;> rfl
        right_inv := fun i => by rcases i with ⟨_ | i, h⟩ <;> rfl }
  let es : ∀ d, d ≠ 0 → ({i // col i = d} ≃ {i // col' i = d}) := fun d hd =>
    { toFun := fun i => ⟨some i.1, i.2⟩
      invFun := fun i => match i with
        | ⟨none, h⟩ => absurd h (Ne.symm hd)
        | ⟨some i, h⟩ => ⟨i, h⟩
      left_inv := fun i => rfl
      right_inv := fun i => by rcases i with ⟨_ | i, h⟩; exacts [absurd h (Ne.symm hd), rfl] }
  let e' : ∀ d, Fin (g' d) ≃ {i // col' i = d} := fun d =>
    match d with
    | 0 => e0
    | 1 => (e 1).trans (es 1 (by decide))
    | 2 => (e 2).trans (es 2 (by decide))
  have key : ∀ (a b : Fin 3) (i : I),
      (M.addCurve 0).curveWord a b (some i) = M.curveWord a b i := fun a b i => by
    rw [curveWord, curveList_addCurve_some]
    rfl
  have hmap : ∀ {α β : Type} (l : List (α ⊕ β)),
      l.map (Sum.map (Equiv.refl α) (Equiv.refl β)) = l := fun l =>
    (List.map_congr_left fun s _ => by cases s <;> rfl).trans (List.map_id l)
  rw [value_eq_toCode P Q R ΛA ΛB ΛC (M.addCurve 0) e', value_eq_toCode P Q R ΛA ΛB ΛC M e,
    ← TripleCode.value_addEmpty P Q R ΛA ΛB ΛC (M.toCode e)]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine Eq.trans ?_ (hmap _).symm
    cases i using Fin.cases with
    | zero =>
      show (M.addCurve 0).curveWord 2 1 none = []
      rw [curveWord, curveList_addCurve_none]
      rfl
    | succ i => exact key 2 1 (e 0 i).1
  · refine Eq.trans ?_ (hmap _).symm
    exact key 2 0 (e 1 i).1
  · refine Eq.trans ?_ (hmap _).symm
    exact key 0 1 (e 2 i).1

/-- A further curve multiplies the value by the counit of the element of its colour. -/
theorem value_addCurve (M : Marking col X) (c : Fin 3) :
    (M.addCurve c).value P Q R ΛA ΛB ΛC =
      ![Coalgebra.counit (R := k) ΛA, Coalgebra.counit ΛB, Coalgebra.counit ΛC] c *
        M.value P Q R ΛA ΛB ΛC := by
  fin_cases c
  · exact value_addCurve_zero P Q R ΛA ΛB ΛC M
  · refine (value_shift P Q R ΛA ΛB ΛC (M.addCurve 1)).symm.trans ?_
    refine ((value_eq_of_equiv Q R P ΛB ΛC ΛA (M := M.shift.addCurve 0)
      (N := (M.addCurve 1).shift) (Equiv.refl _) (fun i => ?_) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl) fun i x y hx _ h => ?_).trans
      (value_addCurve_zero Q R P ΛB ΛC ΛA M.shift)).trans ?_
    · rcases i with _ | i
      exacts [(by decide : (1 : Fin 3) - 1 = 0), rfl]
    · rcases i with _ | i
      exacts [absurd hx not_on_addCurve_none, h]
    · rw [value_shift]; rfl
  · refine ((value_shift Q R P ΛB ΛC ΛA (M.addCurve 2).shift).trans
      (value_shift P Q R ΛA ΛB ΛC (M.addCurve 2))).symm.trans ?_
    refine ((value_eq_of_equiv R P Q ΛC ΛA ΛB (M := M.shift.shift.addCurve 0)
      (N := (M.addCurve 2).shift.shift) (Equiv.refl _) (fun i => ?_) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl) fun i x y hx _ h => ?_).trans
      (value_addCurve_zero R P Q ΛC ΛA ΛB M.shift.shift)).trans ?_
    · rcases i with _ | i
      exacts [(by decide : (2 : Fin 3) - 1 - 1 = 0), rfl]
    · rcases i with _ | i
      exacts [absurd hx not_on_addCurve_none, h]
    · rw [value_shift, value_shift]; rfl

end Marking

end HandleCalculus

end
