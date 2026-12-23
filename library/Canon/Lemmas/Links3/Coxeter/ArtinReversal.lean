/-
Braid relations read backwards.
-/
import Canon.Lemmas.Coxeter.HeckeBraid
import Canon.Lemmas.Links3.Coxeter.SimpleElement
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Braid relations read backwards

* `Published3.Coxeter.lift_op_eq`: a family in a monoid that satisfies the braid relations satisfies
  them in the opposite monoid.
-/

namespace Published3.Coxeter

open CoxeterSystem MulOpposite

variable {B G : Type*} [Monoid G] {M : CoxeterMatrix B} {f : B → G}

/-- The product along a word in the opposite monoid. -/
theorem lift_op_ofList (f : B → G) (ω : List B) :
    FreeMonoid.lift (fun s => op (f s)) (FreeMonoid.ofList ω) = op (ω.reverse.map f).prod := by
  rw [FreeMonoid.lift_ofList]
  induction ω with
  | nil => rfl
  | cons s ω ih => simp [ih]

/-- The braid relations hold in the opposite monoid. -/
theorem lift_op_eq (hf : M.BraidRelationsHold f) {u v : FreeMonoid B} (h : braidRel M u v) :
    FreeMonoid.lift (fun s => op (f s)) u = FreeMonoid.lift (fun s => op (f s)) v := by
  obtain ⟨s, t, -, -, rfl, rfl⟩ := h
  rw [lift_op_ofList, lift_op_ofList, braidWord, braidWord, CoxeterMatrix.reverse_alternatingWord,
    CoxeterMatrix.reverse_alternatingWord, M.symmetric t s]
  have h1 := hf s t
  rw [braidWord, braidWord, M.symmetric t s] at h1
  split_ifs
  · rw [h1]
  · rw [h1]

end Published3.Coxeter
