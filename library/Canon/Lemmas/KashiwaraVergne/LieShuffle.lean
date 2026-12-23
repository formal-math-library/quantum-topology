import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.GroupLike

/-!
# Lie series and shuffles

Friedrichs' criterion in coordinates: a noncommutative formal series over a field of
characteristic zero is a Lie series exactly when, for all words `u` and `v`, the sum of its
coefficients on the shuffles of `u` and `v` is its coefficient on `u` if `v` is empty, plus its
coefficient on `v` if `u` is empty (`KV.mem_lie_iff_sum_coeff_shuffles`). For nonempty words
these are the shuffle relations between the coefficients of a Lie series.
-/

open GradedCompletion FreeAlgebra

open scoped TensorProduct

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The coordinate on a word `u` of the term of degree `d` of a series: the coefficient of `u`
if `u` has length `d`, and zero otherwise. -/
private theorem repr_component_ofList {Y : Type*} (f : Ass K Y) (d : ℕ) (u : List Y) :
    (basisFreeMonoid K Y).repr (component (gradedPart K Y) d f) (FreeMonoid.ofList u) =
      if u.length = d then coeff u f else 0 := by
  split_ifs with h
  · subst h
    rfl
  · exact repr_eq_zero_of_mem_gradedPart (Ass.component_mem d f) h

/-- The coordinate of `1` on a word: one on the empty word, and zero otherwise. -/
private theorem repr_one_ofList {Y : Type*} (u : List Y) :
    (basisFreeMonoid K Y).repr (1 : FreeAlgebra K Y) (FreeMonoid.ofList u) =
      if u = [] then 1 else 0 := by
  classical
  have h1 : (1 : FreeAlgebra K Y) = basisFreeMonoid K Y 1 := by simp [basisFreeMonoid_apply]
  rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hu : u = []
  · subst hu
    rw [if_pos FreeMonoid.ofList_nil.symm, if_pos rfl]
  · rw [if_neg hu, if_neg]
    exact fun h => hu (FreeMonoid.ofList.injective h.symm)

/-- **Friedrichs' criterion** in coordinates, in characteristic zero: a series is a Lie series
exactly when, for all words `u` and `v`, the sum of its coefficients on the shuffles of `u` and
`v` is its coefficient on `u` if `v` is empty, plus its coefficient on `v` if `u` is empty. -/
theorem mem_lie_iff_sum_coeff_shuffles {Y : Type*} [CharZero K] {f : Ass K Y} :
    f ∈ lie K Y ↔ ∀ u v : List Y, ((shuffles u v).map fun w => coeff w f).sum =
      (if v = [] then coeff u f else 0) + (if u = [] then coeff v f else 0) := by
  rw [mem_lie_iff_freeComul]
  have key : ∀ (d : ℕ) (u v : List Y),
      ((basisFreeMonoid K Y).tensorProduct (basisFreeMonoid K Y)).repr
        (component (gradedPart K Y) d f ⊗ₜ[K] 1 + 1 ⊗ₜ[K] component (gradedPart K Y) d f)
        (FreeMonoid.ofList u, FreeMonoid.ofList v) =
      if u.length + v.length = d then
        (if v = [] then coeff u f else 0) + (if u = [] then coeff v f else 0) else 0 := by
    intro d u v
    rw [map_add, Finsupp.add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, repr_component_ofList, repr_component_ofList,
      repr_one_ofList, repr_one_ofList, smul_eq_mul, smul_eq_mul]
    cases u <;> cases v <;> simp
    split_ifs <;> simp
  constructor
  · intro h u v
    have h1 := congrArg (fun T => ((basisFreeMonoid K Y).tensorProduct
      (basisFreeMonoid K Y)).repr T (FreeMonoid.ofList u, FreeMonoid.ofList v))
      (h (u.length + v.length))
    simp only [Ass.repr_freeComul_component, key, if_pos] at h1
    exact h1
  · intro h d
    apply ((basisFreeMonoid K Y).tensorProduct (basisFreeMonoid K Y)).repr.injective
    ext ⟨u, v⟩
    rw [show u = FreeMonoid.ofList (FreeMonoid.toList u) from rfl,
      show v = FreeMonoid.ofList (FreeMonoid.toList v) from rfl,
      Ass.repr_freeComul_component, key, h]

end KV
