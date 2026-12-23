/-
A pair of curves that cross once added to a marking.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code
import Mathlib.Tactic.FinCases

/-!
# A further pair of curves that cross once

A marking may get two further curves, of the first and of the second colour, that cross each
other once and have no other crossing.  Its value is multiplied by their pairing.

## Main definitions and results

* `HandleCalculus.Marking.addPair`.
* `HandleCalculus.Marking.value_addPair`.
-/

open Function

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X : Type}

/-- The colours with a further curve of the first and one of the second colour. -/
abbrev pairCol (col : I → Fin 3) : Option (Option I) → Fin 3 :=
  fun i => i.elim 0 fun j => j.elim 1 col

/-- The marking with two further curves that cross once, at the positions `a` and `b` and with
the sign `σ`. -/
def addPair (M : Marking col X) (σ : ℤˣ) (a b : ℝ) : Marking (pairCol col) (Option X) where
  miss x := x.elim 2 M.miss
  curve x d := x.elim (if d = 0 then none else some none) fun y => some (some (M.curve y d))
  time x d := x.elim (if d = 0 then a else b) fun y => M.time y d
  sign x := x.elim σ M.sign
  col_curve x d h := by
    rcases x with _ | y
    · fin_cases d
      exacts [rfl, rfl, absurd rfl h]
    · exact M.col_curve y d h
  time_inj x y d hx hy hc ht := by
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · simp only [Option.elim] at hc
      split_ifs at hc; simp at hc
    · simp only [Option.elim] at hc
      split_ifs at hc; simp at hc
    · exact congrArg some (M.time_inj x y d hx hy (by simpa using hc) ht)

variable {M : Marking col X} {σ : ℤˣ} {a b : ℝ}

/-- The further crossing is on the further curves alone. -/
theorem on_addPair_none {i : Option (Option I)} :
    (M.addPair σ a b).On none i ↔ i = none ∨ i = some none := by
  rcases i with _ | _ | i
  · simp [On, addPair]
  · simp [On, addPair]
  · simp only [On, addPair, Option.elim_some, Option.elim_none, reduceCtorEq, false_or,
      Option.some.injEq, iff_false, not_and]
    intro _ h
    split_ifs at h; simp at h

/-- The other crossings are where they were. -/
theorem on_addPair_some {x : X} {i : Option (Option I)} :
    (M.addPair σ a b).On (some x) i ↔ ∃ j, i = some (some j) ∧ M.On x j := by
  rcases i with _ | _ | i <;> simp [On, addPair]

variable [Finite X]

/-- Either further curve has the further crossing alone. -/
theorem curveList_addPair_pair {i : Option (Option I)} (hi : i = none ∨ i = some none) :
    (M.addPair σ a b).curveList i = [none] :=
  (eq_curveList (List.pairwise_singleton _ _) fun x => by
    rcases x with _ | x
    · simp [on_addPair_none, hi]
    · rcases hi with rfl | rfl <;> simp [on_addPair_some]).symm

/-- The other curves keep their lists. -/
theorem curveList_addPair_some (i : I) :
    (M.addPair σ a b).curveList (some (some i)) = (M.curveList i).map some :=
  (eq_curveList (M := M.addPair σ a b) (i := some (some i)) (l := (M.curveList i).map some)
    (List.pairwise_map.2 (pairwise_curveList (M := M) (i := i))) fun x => by
    rcases x with _ | x
    · simp [on_addPair_none]
    · rw [List.mem_map_of_injective (Option.some_injective _), mem_curveList, on_addPair_some]
      simp).symm

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

open Trisection.Code (signMap) in
/-- Two further curves that cross once multiply the value by their pairing. -/
theorem value_addPair :
    (M.addPair σ a b).value P Q R ΛA ΛB ΛC =
      P (signMap k σ ΛA) ΛB * M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let g : Fin 3 → ℕ := fun d => Fintype.card {i // col i = d}
  let e : ∀ d, Fin (g d) ≃ {i // col i = d} := fun d => (Fintype.equivFin _).symm
  let E0 : Option {i // col i = 0} ≃ {i // pairCol col i = 0} :=
    { toFun := fun o => o.elim ⟨none, rfl⟩ fun i => ⟨some (some i.1), i.2⟩
      invFun := fun i => match i with
        | ⟨none, _⟩ => none
        | ⟨some none, h⟩ => absurd h (show (1 : Fin 3) ≠ 0 by decide)
        | ⟨some (some i), h⟩ => some ⟨i, h⟩
      left_inv := fun o => by rcases o with _ | ⟨i, h⟩ <;> rfl
      right_inv := fun i => by
        rcases i with ⟨_ | _ | i, h⟩
        exacts [rfl, absurd h (show (1 : Fin 3) ≠ 0 by decide), rfl] }
  let E1 : Option {i // col i = 1} ≃ {i // pairCol col i = 1} :=
    { toFun := fun o => o.elim ⟨some none, rfl⟩ fun i => ⟨some (some i.1), i.2⟩
      invFun := fun i => match i with
        | ⟨none, h⟩ => absurd h (show (0 : Fin 3) ≠ 1 by decide)
        | ⟨some none, _⟩ => none
        | ⟨some (some i), h⟩ => some ⟨i, h⟩
      left_inv := fun o => by rcases o with _ | ⟨i, h⟩ <;> rfl
      right_inv := fun i => by
        rcases i with ⟨_ | _ | i, h⟩
        exacts [absurd h (show (0 : Fin 3) ≠ 1 by decide), rfl, rfl] }
  let E2 : {i // col i = 2} ≃ {i // pairCol col i = 2} :=
    { toFun := fun i => ⟨some (some i.1), i.2⟩
      invFun := fun i => match i with
        | ⟨none, h⟩ => absurd h (show (0 : Fin 3) ≠ 2 by decide)
        | ⟨some none, h⟩ => absurd h (show (1 : Fin 3) ≠ 2 by decide)
        | ⟨some (some i), h⟩ => ⟨i, h⟩
      left_inv := fun i => rfl
      right_inv := fun i => by
        rcases i with ⟨_ | _ | i, h⟩
        exacts [absurd h (show (0 : Fin 3) ≠ 2 by decide),
          absurd h (show (1 : Fin 3) ≠ 2 by decide), rfl] }
  let g' : Fin 3 → ℕ := ![g 0 + 1, g 1 + 1, g 2]
  let e' : ∀ d, Fin (g' d) ≃ {i // pairCol col i = d} := fun d =>
    match d with
    | 0 => ((finSuccEquiv _).trans (e 0).optionCongr).trans E0
    | 1 => ((finSuccEquiv _).trans (e 1).optionCongr).trans E1
    | 2 => (e 2).trans E2
  let N := M.addPair σ a b
  let X0 : {x // M.miss x = 0} ≃ {x // N.miss x = 0} :=
    { toFun := fun x => ⟨some x.1, x.2⟩
      invFun := fun x => match x with
        | ⟨none, h⟩ => absurd h (show (2 : Fin 3) ≠ 0 by decide)
        | ⟨some x, h⟩ => ⟨x, h⟩
      left_inv := fun x => rfl
      right_inv := fun x => by
        rcases x with ⟨_ | x, h⟩
        exacts [absurd h (show (2 : Fin 3) ≠ 0 by decide), rfl] }
  let X1 : {x // M.miss x = 1} ≃ {x // N.miss x = 1} :=
    { toFun := fun x => ⟨some x.1, x.2⟩
      invFun := fun x => match x with
        | ⟨none, h⟩ => absurd h (show (2 : Fin 3) ≠ 1 by decide)
        | ⟨some x, h⟩ => ⟨x, h⟩
      left_inv := fun x => rfl
      right_inv := fun x => by
        rcases x with ⟨_ | x, h⟩
        exacts [absurd h (show (2 : Fin 3) ≠ 1 by decide), rfl] }
  let X2 : Option {x // M.miss x = 2} ≃ {x // N.miss x = 2} :=
    { toFun := fun o => o.elim ⟨none, rfl⟩ fun x => ⟨some x.1, x.2⟩
      invFun := fun x => match x with
        | ⟨none, _⟩ => none
        | ⟨some x, h⟩ => some ⟨x, h⟩
      left_inv := fun o => by rcases o with _ | ⟨x, h⟩ <;> rfl
      right_inv := fun x => by rcases x with ⟨_ | x, h⟩ <;> rfl }
  rw [value_eq_toCode P Q R ΛA ΛB ΛC N e', value_eq_toCode P Q R ΛA ΛB ΛC M e,
    ← TripleCode.value_addHandle P Q R ΛA ΛB ΛC (M.toCode e) σ]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    X2 X0 X1 (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun x => ?_) (fun _ => rfl) (fun _ => rfl)
  · cases i using Fin.cases with
    | zero =>
      show N.curveWord 2 1 none = _
      rw [curveWord, curveList_addPair_pair (Or.inl rfl)]
      simp [toPair, N, addPair]
      rfl
    | succ i =>
      show N.curveWord 2 1 (some (some (e 0 i).1)) = _
      rw [curveWord, curveList_addPair_some]
      simp only [toCode, curveWord, Fin.cons_succ, List.map_filterMap, List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      simp only [comp_apply, toPair, N, addPair, Option.elim_some]
      by_cases h : M.miss x = 2 <;> by_cases h' : M.miss x = 1 <;> simp [h, h'] <;> rfl
  · cases i using Fin.cases with
    | zero =>
      show N.curveWord 2 0 (some none) = _
      rw [curveWord, curveList_addPair_pair (Or.inr rfl)]
      simp [toPair, N, addPair]
      rfl
    | succ i =>
      show N.curveWord 2 0 (some (some (e 1 i).1)) = _
      rw [curveWord, curveList_addPair_some]
      simp only [toCode, curveWord, Fin.cons_succ, List.map_filterMap, List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      simp only [comp_apply, toPair, N, addPair, Option.elim_some]
      by_cases h : M.miss x = 2 <;> by_cases h' : M.miss x = 0 <;> simp [h, h'] <;> rfl
  · show N.curveWord 0 1 (some (some (e 2 i).1)) = _
    rw [curveWord, curveList_addPair_some]
    simp only [toCode, curveWord, List.map_filterMap, List.filterMap_map]
    refine List.filterMap_congr fun x _ => ?_
    simp only [comp_apply, toPair, N, addPair, Option.elim_some]
    by_cases h : M.miss x = 0 <;> by_cases h' : M.miss x = 1 <;> simp [h, h'] <;> rfl
  · rcases x with _ | x <;> rfl

end Marking

end HandleCalculus

end
