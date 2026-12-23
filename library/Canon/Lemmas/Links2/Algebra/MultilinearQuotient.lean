import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Multilinear maps on quotients

A multilinear map that vanishes as soon as one of its arguments lies in the kernel of a surjective
linear map descends to the images of these linear maps.

## Main definitions

* `MultilinearMap.descend`: the descended multilinear map.
-/

namespace MultilinearMap

open Function

variable {R ι N : Type*} {M M' : ι → Type*} [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommGroup (M' i)] [∀ i, Module R (M' i)] [AddCommGroup N] [Module R N] [Finite ι]
  (f : MultilinearMap R M N) (p : ∀ i, M i →ₗ[R] M' i) (hp : ∀ i, Surjective (p i))
  (hf : ∀ x i, p i (x i) = 0 → f x = 0)

include hf

/-- A multilinear map that vanishes on the kernels has equal values at arguments with equal
images. -/
theorem eq_of_forall_map_eq {x y : ∀ i, M i} (h : ∀ i, p i (x i) = p i (y i)) : f x = f y := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, f (s.piecewise x y) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert a s ha ih =>
      have hy : s.piecewise x y = update (s.piecewise x y) a (y a) := by
        rw [← Finset.piecewise_eq_of_notMem s x y ha, update_eq_self]
      rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
      nth_rw 2 [hy]
      rw [← f.map_update_sub]
      refine hf _ a ?_
      rw [update_self, map_sub, h, sub_self]
  simpa using key Finset.univ

/-- Replacing the preimage of one argument. -/
theorem map_surjInv_update [DecidableEq ι] (x : ∀ i, M' i) (i : ι) (a : M i) :
    f (fun j => surjInv (hp j) (update x i (p i a) j)) =
      f (update (fun j => surjInv (hp j) (x j)) i a) :=
  f.eq_of_forall_map_eq p hf fun j => by
    refine (surjInv_eq (hp j) _).trans ?_
    obtain rfl | hj := eq_or_ne j i
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]
      exact (surjInv_eq (hp j) _).symm

/-- The multilinear map on the images of surjective linear maps that is given by a multilinear map
which vanishes as soon as one argument lies in the kernel. -/
noncomputable def descend : MultilinearMap R M' N where
  toFun x := f fun i => surjInv (hp i) (x i)
  map_update_add' x i a b := by
    obtain ⟨a, rfl⟩ := hp i a
    obtain ⟨b, rfl⟩ := hp i b
    rw [← map_add, map_surjInv_update f p hp hf, map_surjInv_update f p hp hf,
      map_surjInv_update f p hp hf, f.map_update_add]
  map_update_smul' x i r a := by
    obtain ⟨a, rfl⟩ := hp i a
    rw [← map_smul, map_surjInv_update f p hp hf, map_surjInv_update f p hp hf, f.map_update_smul]

/-- The descended map takes the values of the given one. -/
@[simp]
theorem descend_apply (x : ∀ i, M i) : f.descend p hp hf (fun i => p i (x i)) = f x :=
  f.eq_of_forall_map_eq p hf fun i => surjInv_eq (hp i) _

end MultilinearMap
