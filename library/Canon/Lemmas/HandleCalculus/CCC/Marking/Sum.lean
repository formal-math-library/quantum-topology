/-
Two markings side by side.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum

/-!
# Markings side by side

Two systems of curves without common crossings make one system, and the value of its marking is
the product of the two values.

## Main definitions and results

* `HandleCalculus.TripleCode.value_append`.
* `HandleCalculus.Marking.sum`, `HandleCalculus.Marking.value_sum`.
-/

open Function

noncomputable section

namespace HandleCalculus

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

private theorem sum_arrow_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Fintype γ] {M : Type*} [AddCommMonoid M] (f : (α ⊕ β → γ) → M) :
    ∑ h, f h = ∑ a, ∑ b, f (Sum.elim a b) :=
  ((Equiv.sumArrowEquivProdArrow α β γ).symm.sum_comp f).symm.trans (Fintype.sum_prod_type _)

/-- Two codes side by side multiply their values. -/
theorem TripleCode.value_append {gA gB gC gA' gB' gC' : ℕ} {XAB XBC XCA XAB' XBC' XCA' : Type*}
    [Fintype XAB] [DecidableEq XAB] [Fintype XBC] [DecidableEq XBC] [Fintype XCA]
    [DecidableEq XCA] [Fintype XAB'] [DecidableEq XAB'] [Fintype XBC'] [DecidableEq XBC']
    [Fintype XCA'] [DecidableEq XCA'] (L : TripleCode gA gB gC XAB XBC XCA)
    (L' : TripleCode gA' gB' gC' XAB' XBC' XCA') :
    (TripleCode.mk
        (Fin.append (fun i => (L.curveA i).map (Sum.map Sum.inl Sum.inl))
          fun i => (L'.curveA i).map (Sum.map Sum.inr Sum.inr) :
          Fin (gA + gA') → List ((XAB ⊕ XAB') ⊕ (XCA ⊕ XCA')))
        (Fin.append (fun i => (L.curveB i).map (Sum.map Sum.inl Sum.inl))
          fun i => (L'.curveB i).map (Sum.map Sum.inr Sum.inr) :
          Fin (gB + gB') → List ((XAB ⊕ XAB') ⊕ (XBC ⊕ XBC')))
        (Fin.append (fun i => (L.curveC i).map (Sum.map Sum.inl Sum.inl))
          fun i => (L'.curveC i).map (Sum.map Sum.inr Sum.inr) :
          Fin (gC + gC') → List ((XBC ⊕ XBC') ⊕ (XCA ⊕ XCA')))
        (Sum.elim L.signAB L'.signAB) (Sum.elim L.signBC L'.signBC)
        (Sum.elim L.signCA L'.signCA)).value P Q R ΛA ΛB ΛC =
      L.value P Q R ΛA ΛB ΛC * L'.value P Q R ΛA ΛB ΛC := by
  simp only [value, sum_arrow_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
  refine ((Finset.sum_congr rfl fun a' _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun c _ => ?_)
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c' _ => ?_
  simp only [curvesValue, Fin.prod_univ_add, Fin.append_left, Fin.append_right, List.map_map,
    Sum.elim_comp_map]
  simp only [comp_def, Sum.elim_inl, Sum.elim_inr]
  ring

namespace Marking

variable {I J : Type*} {col : I → Fin 3} {col' : J → Fin 3} {X Y : Type}

/-- Two markings of separate curves as one. -/
def sum (M : Marking col X) (N : Marking col' Y) : Marking (Sum.elim col col') (X ⊕ Y) where
  miss := Sum.elim M.miss N.miss
  curve := Sum.elim (fun x d => .inl (M.curve x d)) fun y d => .inr (N.curve y d)
  time := Sum.elim M.time N.time
  sign := Sum.elim M.sign N.sign
  col_curve
    | .inl x, d, h => M.col_curve x d h
    | .inr y, d, h => N.col_curve y d h
  time_inj
    | .inl x, .inl x', d, hx, hy, hc, ht =>
      congrArg Sum.inl (M.time_inj x x' d hx hy (Sum.inl_injective hc) ht)
    | .inr y, .inr y', d, hx, hy, hc, ht =>
      congrArg Sum.inr (N.time_inj y y' d hx hy (Sum.inr_injective hc) ht)

variable {M : Marking col X} {N : Marking col' Y}

/-- The crossings on a curve of the first marking. -/
theorem on_sum_inl {z : X ⊕ Y} {i : I} :
    (M.sum N).On z (.inl i) ↔ ∃ x, z = .inl x ∧ M.On x i := by
  rcases z with x | y <;> simp [On, sum]

/-- The crossings on a curve of the second marking. -/
theorem on_sum_inr {z : X ⊕ Y} {j : J} :
    (M.sum N).On z (.inr j) ↔ ∃ y, z = .inr y ∧ N.On y j := by
  rcases z with x | y <;> simp [On, sum]

variable [Finite X] [Finite Y]

/-- The list of a curve of the first marking. -/
theorem curveList_sum_inl (i : I) :
    (M.sum N).curveList (.inl i) = (M.curveList i).map .inl :=
  (eq_curveList (M := M.sum N) (i := .inl i)
    (List.pairwise_map.2 (pairwise_curveList (M := M) (i := i))) fun z => by
      rw [List.mem_map, on_sum_inl]
      simp only [mem_curveList]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, e.symm, hx⟩, fun ⟨x, e, hx⟩ => ⟨x, hx, e.symm⟩⟩).symm

/-- The list of a curve of the second marking. -/
theorem curveList_sum_inr (j : J) :
    (M.sum N).curveList (.inr j) = (N.curveList j).map .inr :=
  (eq_curveList (M := M.sum N) (i := .inr j)
    (List.pairwise_map.2 (pairwise_curveList (M := N) (i := j))) fun z => by
      rw [List.mem_map, on_sum_inr]
      simp only [mem_curveList]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, e.symm, hx⟩, fun ⟨x, e, hx⟩ => ⟨x, hx, e.symm⟩⟩).symm

variable [Finite I] [Finite J]

/-- The value of two markings side by side is the product of their values. -/
theorem value_sum : (M.sum N).value P Q R ΛA ΛB ΛC =
    M.value P Q R ΛA ΛB ΛC * N.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let e : ∀ d, Fin (Fintype.card {i // col i = d}) ≃ {i // col i = d} := fun d =>
    (Fintype.equivFin _).symm
  let e' : ∀ d, Fin (Fintype.card {j // col' j = d}) ≃ {j // col' j = d} := fun d =>
    (Fintype.equivFin _).symm
  let E : ∀ d, Fin (Fintype.card {i // col i = d} + Fintype.card {j // col' j = d}) ≃
      {i // Sum.elim col col' i = d} := fun d =>
    (finSumFinEquiv.symm.trans ((e d).sumCongr (e' d))).trans
      { toFun := Sum.elim (fun i => ⟨.inl i.1, i.2⟩) fun j => ⟨.inr j.1, j.2⟩
        invFun := fun i => match i with
          | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
          | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
        left_inv := fun i => by rcases i with i | j <;> rfl
        right_inv := fun i => by rcases i with ⟨i | j, h⟩ <;> rfl }
  let X' : ∀ d, {x // M.miss x = d} ⊕ {y // N.miss y = d} ≃ {z // (M.sum N).miss z = d} := fun d =>
    { toFun := Sum.elim (fun x => ⟨.inl x.1, x.2⟩) fun y => ⟨.inr y.1, y.2⟩
      invFun := fun z => match z with
        | ⟨.inl x, h⟩ => .inl ⟨x, h⟩
        | ⟨.inr y, h⟩ => .inr ⟨y, h⟩
      left_inv := fun z => by rcases z with x | y <;> rfl
      right_inv := fun z => by rcases z with ⟨x | y, h⟩ <;> rfl }
  have key : ∀ (a b c : Fin 3),
      (∀ i, (M.sum N).curveWord a b (E c (Fin.castAdd _ i)).1 =
        ((M.curveWord a b (e c i).1).map (Sum.map Sum.inl Sum.inl)).map
          (Sum.map (X' a) (X' b))) ∧
      ∀ j, (M.sum N).curveWord a b (E c (Fin.natAdd _ j)).1 =
        ((N.curveWord a b (e' c j).1).map (Sum.map Sum.inr Sum.inr)).map
          (Sum.map (X' a) (X' b)) := fun a b c => by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [show (E c (Fin.castAdd _ i)).1 = .inl (e c i).1 by simp [E], curveWord, curveWord,
        curveList_sum_inl, List.map_map, List.map_filterMap, List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      simp only [comp_apply, toPair, sum, Sum.elim_inl]
      by_cases h : M.miss x = a <;> by_cases h' : M.miss x = b <;>
        simp [h, h', X'] <;> first | rfl | (split_ifs <;> rfl)
    · rw [show (E c (Fin.natAdd _ j)).1 = .inr (e' c j).1 by simp [E], curveWord, curveWord,
        curveList_sum_inr, List.map_map, List.map_filterMap, List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      simp only [comp_apply, toPair, sum, Sum.elim_inr]
      by_cases h : N.miss x = a <;> by_cases h' : N.miss x = b <;>
        simp [h, h', X'] <;> first | rfl | (split_ifs <;> rfl)
  rw [value_eq_toCode P Q R ΛA ΛB ΛC (M.sum N) E, value_eq_toCode P Q R ΛA ΛB ΛC M e,
    value_eq_toCode P Q R ΛA ΛB ΛC N e', ← TripleCode.value_append]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC _ _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (X' 2) (X' 0) (X' 1) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun x => ?_) (fun x => ?_)
    fun x => ?_
  · cases i using Fin.addCases with
    | left i => simpa [toCode] using (key 2 1 0).1 i
    | right j => simpa [toCode] using (key 2 1 0).2 j
  · cases i using Fin.addCases with
    | left i => simpa [toCode] using (key 2 0 1).1 i
    | right j => simpa [toCode] using (key 2 0 1).2 j
  · cases i using Fin.addCases with
    | left i => simpa [toCode] using (key 0 1 2).1 i
    | right j => simpa [toCode] using (key 0 1 2).2 j
  all_goals rcases x with x | x <;> rfl

end Marking

end HandleCalculus

end
