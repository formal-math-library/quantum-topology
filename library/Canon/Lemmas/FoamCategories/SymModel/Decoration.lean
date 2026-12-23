/-
Elementary functions of pigment sets: the values of the decorations in the colouring model.
-/
import Canon.Lemmas.FoamCategories.SymModel.Residue
import Canon.Lemmas.FoamCategories.SymModel.Colouring
import Mathlib.Tactic.LinearCombination

/-!
# The values of decorations

* `FoamCat.SymModel.elemOn`: the elementary function of the pigments on a facet.
* `FoamCat.SymModel.elemOn_union`: dot migration.
* `FoamCat.SymModel.map_elemOn`: naturality.
-/

namespace FoamCat.SymModel

open Finset

variable {C : Type*} [CommRing C] {ι : Type*} (x : ι → C)

/-- The `k`-th elementary function of the elements indexed by `S`. -/
noncomputable def elemOn (S : Finset ι) (k : ℕ) : C :=
  (-1) ^ k * signedElemOn x S k

/-- The elementary function of degree zero is one. -/
@[simp]
theorem elemOn_zero (S : Finset ι) : elemOn x S 0 = 1 := by
  simp [elemOn]

/-- The elementary functions of degree beyond the number of elements vanish. -/
theorem elemOn_eq_zero (S : Finset ι) {k : ℕ} (hk : S.card < k) : elemOn x S k = 0 := by
  rw [elemOn, signedElemOn_eq_zero x S hk, mul_zero]

/-- The first elementary function of a singleton is its element. -/
theorem elemOn_singleton (a : ι) : elemOn x {a} 1 = x a := by
  classical
  have h := signedElemOn_insert x (S := (∅ : Finset ι)) (a := a) (notMem_empty a) 0
  rw [signedElemOn_eq_zero x ∅ (by simp), signedElemOn_zero] at h
  simp only [insert_empty_eq] at h
  rw [elemOn, h]
  ring

/-- The signed elementary functions of a disjoint union. -/
theorem signedElemOn_union [DecidableEq ι] {A B : Finset ι} (h : Disjoint A B) (s : ℕ) :
    signedElemOn x (A ∪ B) s =
      ∑ l ∈ range (s + 1), signedElemOn x A (s - l) * signedElemOn x B l := by
  rw [signedElemOn, signedElemSeries, prod_union h, mul_comm, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- **Dot migration**: the elementary functions of a disjoint union. -/
theorem elemOn_union [DecidableEq ι] {A B : Finset ι} (h : Disjoint A B) (s : ℕ) :
    elemOn x (A ∪ B) s = ∑ l ∈ range (s + 1), elemOn x A (s - l) * elemOn x B l := by
  rw [elemOn, signedElemOn_union x h, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [elemOn, elemOn, show (-1 : C) ^ s = (-1) ^ (s - l) * (-1) ^ l by
    rw [← pow_add]
    congr 1
    omega]
  ring

/-- The elementary functions with one more pigment. -/
theorem elemOn_insert [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) (j : ℕ) :
    elemOn x (insert i S) (j + 1) = elemOn x S (j + 1) + x i * elemOn x S j := by
  rw [elemOn, elemOn, elemOn, signedElemOn_insert x hi, pow_succ]
  ring

/-- A map of rings takes elementary functions to elementary functions. -/
theorem map_elemOn {D : Type*} [CommRing D] (φ : C →+* D) (x : ι → C) (S : Finset ι) (j : ℕ) :
    φ (elemOn x S j) = elemOn (φ ∘ x) S j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => rw [elemOn_eq_zero _ _ (by simp), elemOn_eq_zero _ _ (by simp), map_zero]
  | insert i S hi ih =>
    cases j with
    | zero => simp
    | succ j => rw [elemOn_insert _ hi, elemOn_insert _ hi, map_add, map_mul, ih, ih,
        Function.comp_apply]

/-- Elementary functions of an image. -/
theorem elemOn_image {κ : Type*} [DecidableEq κ] (x : κ → C) (g : ι → κ) (S : Finset ι)
    (hg : Set.InjOn g S) (j : ℕ) :
    elemOn (x ∘ g) S j = elemOn x (S.image g) j := by
  rw [elemOn, elemOn, signedElemOn, signedElemOn, signedElemSeries, signedElemSeries,
    prod_image hg]
  rfl

end FoamCat.SymModel
