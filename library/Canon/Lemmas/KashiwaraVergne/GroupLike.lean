import Canon.KashiwaraVergne.Associator
import Canon.Associator.Drinfeld
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Group-like series: shuffle relations and the coproduct

`KV.Ass K X` is the graded completion of the free algebra, the carrier of
`Associator.IsGroupLike` and `Associator.IsDrinfeldAssociator`. This file proves that the two
descriptions of group-like series and of the inversion relation of a Drinfeld associator agree.

## Main results

* `KV.repr_freeComul`: the coefficient of `u ⊗ v` in the coproduct of a noncommutative
  polynomial is the sum of its coefficients on the shuffles of `u` and `v`.
* `KV.Ass.isGroupLike_iff_comul`: the shuffle relations of `KV.Ass.IsGroupLike` hold exactly
  when `Δ Φ = Φ ⊗ Φ` degree by degree, that is, when `Associator.IsGroupLike` holds.
* `KV.Ass.subst_swap_mul_eq_one_iff`: the inversion relation `Φ(B, A) Φ(A, B) = 1` written with
  `KV.Ass.subst` is the relation written with `Associator.eval`.
-/

namespace KV

open TensorProduct

variable {K : Type*} [Field K] {X : Type*}

/-! ### Shuffles -/

/-- The only shuffle of the empty word with a word is the word. -/
theorem shuffles_nil_left (v : List X) : shuffles [] v = [v] := rfl

/-- The only shuffle of a word with the empty word is the word. -/
theorem shuffles_nil_right (u : List X) : shuffles u [] = [u] := by
  cases u <;> rfl

/-- A shuffle of two non-empty words begins with the first letter of one of them. -/
theorem shuffles_cons_cons (y : X) (u : List X) (z : X) (v : List X) :
    shuffles (y :: u) (z :: v) =
      (shuffles u (z :: v)).map (y :: ·) ++ (shuffles (y :: u) v).map (z :: ·) := rfl

/-- The length of a shuffle, for the recursion step that peels the first letter of the first
word. -/
theorem length_of_mem_shufflesAux (a : X) (u : List X) (r : List X → List (List X))
    (hr : ∀ v, ∀ w ∈ r v, w.length = u.length + v.length) (v : List X) :
    ∀ w ∈ shufflesAux a u r v, w.length = u.length + 1 + v.length := by
  induction v with
  | nil => simp [shufflesAux]
  | cons b v ih =>
    intro w hw
    simp only [shufflesAux, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · rw [List.length_cons, hr _ w' hw', List.length_cons]; ring
    · rw [List.length_cons, ih w' hw', List.length_cons]; ring

/-- A shuffle of two words has the sum of their lengths. -/
theorem length_of_mem_shuffles (u v : List X) :
    ∀ w ∈ shuffles u v, w.length = u.length + v.length := by
  induction u generalizing v with
  | nil => simp [shuffles]
  | cons a u ih => exact length_of_mem_shufflesAux a u (shuffles u) ih v

/-- Occurrences of `x :: w` among words that all begin with `y`. -/
private theorem count_cons_map_cons [DecidableEq X] (x y : X) (w : List X) (L : List (List X)) :
    List.count (x :: w) (L.map (y :: ·)) = if y = x then List.count w L else 0 := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.count_cons, ih, List.count_cons]
    by_cases h : y = x
    · subst h
      simp
    · simp [h]

/-- The empty word does not occur among words that begin with `y`. -/
private theorem count_nil_map_cons [DecidableEq X] (y : X) (L : List (List X)) :
    List.count [] (L.map (y :: ·)) = 0 := by
  rw [List.count_eq_zero]
  intro h
  obtain ⟨w, -, hw⟩ := List.mem_map.1 h
  exact List.cons_ne_nil _ _ hw

/-- Occurrences of a word in a list with one entry. -/
private theorem count_singleton_word [DecidableEq X] (w u : List X) :
    List.count w [u] = if u = w then 1 else 0 := by
  by_cases h : u = w
  · subst h
    simp
  · simp [h]

/-! ### The coproduct of the free algebra in coordinates -/

/-- The variable `x` is the basis word with the single letter `x`. -/
private theorem ι_eq_basis (x : X) :
    FreeAlgebra.ι K x = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.of x) := by
  simp [FreeAlgebra.basisFreeMonoid_apply]

/-- The unit of the free algebra is the basis vector of the empty word. -/
private theorem one_eq_basis : (1 : FreeAlgebra K X) = FreeAlgebra.basisFreeMonoid K X 1 := by
  simp [FreeAlgebra.basisFreeMonoid_apply]

/-- A variable is homogeneous of degree one. -/
private theorem ι_mem_gradedPart (x : X) :
    FreeAlgebra.ι K x ∈ FreeAlgebra.gradedPart K X 1 := by
  rw [ι_eq_basis]
  exact FreeAlgebra.basisFreeMonoid_mem_gradedPart (FreeMonoid.of x)

/-- The coefficient of a word `y :: u` in `x * a`. -/
private theorem repr_ι_mul_cons [DecidableEq X] (x y : X) (a : FreeAlgebra K X) (u : List X) :
    (FreeAlgebra.basisFreeMonoid K X).repr (FreeAlgebra.ι K x * a) (FreeMonoid.ofList (y :: u)) =
      if y = x then (FreeAlgebra.basisFreeMonoid K X).repr a (FreeMonoid.ofList u) else 0 := by
  classical
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart (ι_mem_gradedPart x)]
  have h1 : FreeMonoid.ofList ((FreeMonoid.toList (FreeMonoid.ofList (y :: u))).take 1) =
      FreeMonoid.of y := rfl
  have h2 : (FreeMonoid.toList (FreeMonoid.ofList (y :: u))).drop 1 = u := rfl
  rw [h1, h2, ι_eq_basis, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, one_mul]
  · rw [if_neg h, if_neg, zero_mul]
    intro h'
    exact h (FreeMonoid.of_injective h').symm

/-- The empty word does not occur in `x * a`. -/
private theorem repr_ι_mul_nil (x : X) (a : FreeAlgebra K X) :
    (FreeAlgebra.basisFreeMonoid K X).repr (FreeAlgebra.ι K x * a) (FreeMonoid.ofList []) =
      0 := by
  classical
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart (ι_mem_gradedPart x)]
  have h1 : (FreeMonoid.toList (FreeMonoid.ofList ([] : List X))).take 1 = [] := rfl
  rw [h1, ι_eq_basis, Module.Basis.repr_self, Finsupp.single_apply, if_neg, zero_mul]
  intro h'
  have := congrArg FreeMonoid.length h'
  simp at this

/-- The coefficient of `(y :: u) ⊗ v` in `(x ⊗ 1) * T`. -/
private theorem repr_ι_tmul_one_mul_cons [DecidableEq X] (x y : X)
    (T : FreeAlgebra K X ⊗[K] FreeAlgebra K X) (u : List X) (v : FreeMonoid X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        ((FreeAlgebra.ι K x ⊗ₜ[K] 1) * T) (FreeMonoid.ofList (y :: u), v) =
      if y = x then
        ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
          T (FreeMonoid.ofList u, v)
      else 0 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_ι_mul_cons, Module.Basis.tensorProduct_repr_tmul_apply]
    split_ifs <;> simp
  | add T T' h h' =>
    rw [mul_add, map_add, Finsupp.add_apply, h, h', map_add, Finsupp.add_apply]
    split_ifs <;> simp

/-- No tensor with empty first word occurs in `(x ⊗ 1) * T`. -/
private theorem repr_ι_tmul_one_mul_nil (x : X)
    (T : FreeAlgebra K X ⊗[K] FreeAlgebra K X) (v : FreeMonoid X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        ((FreeAlgebra.ι K x ⊗ₜ[K] 1) * T) (FreeMonoid.ofList [], v) = 0 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_ι_mul_nil, smul_zero]
  | add T T' h h' =>
    rw [mul_add, map_add, Finsupp.add_apply, h, h', add_zero]

/-- The coefficient of `u ⊗ (y :: v)` in `(1 ⊗ x) * T`. -/
private theorem repr_one_tmul_ι_mul_cons [DecidableEq X] (x y : X)
    (T : FreeAlgebra K X ⊗[K] FreeAlgebra K X) (u : FreeMonoid X) (v : List X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        ((1 ⊗ₜ[K] FreeAlgebra.ι K x) * T) (u, FreeMonoid.ofList (y :: v)) =
      if y = x then
        ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
          T (u, FreeMonoid.ofList v)
      else 0 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_ι_mul_cons, Module.Basis.tensorProduct_repr_tmul_apply]
    split_ifs <;> simp
  | add T T' h h' =>
    rw [mul_add, map_add, Finsupp.add_apply, h, h', map_add, Finsupp.add_apply]
    split_ifs <;> simp

/-- No tensor with empty second word occurs in `(1 ⊗ x) * T`. -/
private theorem repr_one_tmul_ι_mul_nil (x : X)
    (T : FreeAlgebra K X ⊗[K] FreeAlgebra K X) (u : FreeMonoid X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        ((1 ⊗ₜ[K] FreeAlgebra.ι K x) * T) (u, FreeMonoid.ofList []) = 0 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_ι_mul_nil, zero_smul]
  | add T T' h h' =>
    rw [mul_add, map_add, Finsupp.add_apply, h, h', add_zero]

/-- The basis vector of the word `x :: w` is `x` times the basis vector of `w`. -/
private theorem basis_cons (x : X) (w : List X) :
    FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList (x :: w)) =
      FreeAlgebra.ι K x * FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList w) := by
  rw [ι_eq_basis, FreeAlgebra.basisFreeMonoid_mul]
  rfl

/-- The variables are primitive for the coproduct `Associator.freeComul`. -/
theorem freeComul_ι (x : X) :
    Associator.freeComul K X (FreeAlgebra.ι K x) =
      FreeAlgebra.ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] FreeAlgebra.ι K x := by
  simp [Associator.freeComul]

/-- The unit of the free monoid is the empty word. -/
private theorem one_eq_ofList_nil : (1 : FreeMonoid X) = FreeMonoid.ofList [] := rfl

/-- A non-empty word is not the unit of the free monoid. -/
private theorem one_ne_ofList_cons (y : X) (u : List X) :
    (1 : FreeMonoid X) ≠ FreeMonoid.ofList (y :: u) := fun h => by
  have := congrArg FreeMonoid.toList h
  exact List.cons_ne_nil _ _ this.symm

/-- The coproduct of a word: the coefficient of `u ⊗ v` is the number of times the word occurs
among the shuffles of `u` and `v`. -/
theorem repr_freeComul_basis [DecidableEq X] (w : List X) : ∀ u v : List X,
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        (Associator.freeComul K X (FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList w)))
        (FreeMonoid.ofList u, FreeMonoid.ofList v) = ((shuffles u v).count w : K) := by
  classical
  induction w with
  | nil =>
    intro u v
    have h1 : FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList ([] : List X)) = 1 :=
      one_eq_basis.symm
    rw [h1, map_one, Algebra.TensorProduct.one_def, one_eq_basis,
      Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    rcases u with _ | ⟨y, u⟩
    · rcases v with _ | ⟨z, v⟩
      · rw [shuffles_nil_left, if_pos one_eq_ofList_nil, count_singleton_word, if_pos rfl]
        simp
      · rw [shuffles_nil_left, if_neg (one_ne_ofList_cons z v), count_singleton_word,
          if_neg (List.cons_ne_nil z v)]
        simp
    · rw [if_neg (one_ne_ofList_cons y u), smul_zero]
      rcases v with _ | ⟨z, v⟩
      · rw [shuffles_nil_right, count_singleton_word, if_neg (List.cons_ne_nil y u)]
        simp
      · rw [shuffles_cons_cons, List.count_append, count_nil_map_cons, count_nil_map_cons]
        simp
  | cons x w ih =>
    intro u v
    rw [basis_cons, map_mul, freeComul_ι, add_mul, map_add, Finsupp.add_apply]
    rcases u with _ | ⟨y, u⟩
    · rw [repr_ι_tmul_one_mul_nil, zero_add, shuffles_nil_left, count_singleton_word]
      rcases v with _ | ⟨z, v⟩
      · rw [repr_one_tmul_ι_mul_nil, if_neg (List.cons_ne_nil x w).symm]
        simp
      · rw [repr_one_tmul_ι_mul_cons, ih, shuffles_nil_left, count_singleton_word]
        by_cases h : z = x
        · subst h
          by_cases h' : v = w
          · subst h'
            simp
          · simp [h']
        · simp [h]
    · rw [repr_ι_tmul_one_mul_cons, ih]
      rcases v with _ | ⟨z, v⟩
      · rw [repr_one_tmul_ι_mul_nil, add_zero, shuffles_nil_right, shuffles_nil_right,
          count_singleton_word, count_singleton_word]
        by_cases h : y = x
        · subst h
          by_cases h' : u = w
          · subst h'
            simp
          · simp [h']
        · simp [h]
      · rw [repr_one_tmul_ι_mul_cons, ih, shuffles_cons_cons, List.count_append,
          count_cons_map_cons, count_cons_map_cons, Nat.cast_add]
        split_ifs <;> simp

/-- Summing the coordinates of `r` times a basis word over a list of words counts the
occurrences of the word in the list. -/
private theorem sum_map_single_eq_count [DecidableEq X] (r : K) (w : List X)
    (L : List (List X)) :
    (L.map fun w' =>
        r * (Finsupp.single (FreeMonoid.ofList w) (1 : K)) (FreeMonoid.ofList w')).sum =
      r * (L.count w : K) := by
  classical
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : l = w
    · subst h
      simp [mul_add, add_comm]
    · have h' : ¬ FreeMonoid.ofList w = FreeMonoid.ofList l := fun e =>
        h (FreeMonoid.ofList.injective e).symm
      simp [h, h']

/-- The coproduct of a noncommutative polynomial, in coordinates: the coefficient of `u ⊗ v` is
the sum of the coefficients of the shuffles of `u` and `v`. -/
theorem repr_freeComul (a : FreeAlgebra K X) (u v : List X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        (Associator.freeComul K X a) (FreeMonoid.ofList u, FreeMonoid.ofList v) =
      ((shuffles u v).map fun w =>
        (FreeAlgebra.basisFreeMonoid K X).repr a (FreeMonoid.ofList w)).sum := by
  classical
  obtain ⟨f, rfl⟩ := (FreeAlgebra.basisFreeMonoid K X).repr.symm.surjective a
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf, hg, List.sum_map_add]
  | single w r =>
    rw [Module.Basis.repr_symm_single, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      show w = FreeMonoid.ofList (FreeMonoid.toList w) from rfl, repr_freeComul_basis,
      ← sum_map_single_eq_count]
    congr 1
    apply List.map_congr_left
    intro w' _
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]

/-! ### Group-like series -/

/-- The coefficient of `u ⊗ v` in the coproduct of the term of degree `d` of a series. -/
theorem Ass.repr_freeComul_component (Φ : Ass K X) (d : ℕ) (u v : List X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        (Associator.freeComul K X
          (GradedCompletion.component (FreeAlgebra.gradedPart K X) d Φ))
        (FreeMonoid.ofList u, FreeMonoid.ofList v) =
      if u.length + v.length = d then ((shuffles u v).map fun w => Ass.coeff w Φ).sum
      else 0 := by
  rw [repr_freeComul]
  split_ifs with h
  · subst h
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [Ass.coeff_eq_repr_component, length_of_mem_shuffles u v w hw]
  · apply List.sum_eq_zero
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
    refine FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem d Φ) ?_
    intro hd
    exact h ((length_of_mem_shuffles u v w hw).symm.trans hd)

/-- The coefficient of `u ⊗ v` in `∑_{i + j = d} Φᵢ ⊗ Φⱼ`. -/
theorem Ass.repr_sum_component_tmul (Φ : Ass K X) (d : ℕ) (u v : List X) :
    ((FreeAlgebra.basisFreeMonoid K X).tensorProduct (FreeAlgebra.basisFreeMonoid K X)).repr
        (∑ p ∈ Finset.antidiagonal d,
          GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 Φ ⊗ₜ[K]
            GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 Φ)
        (FreeMonoid.ofList u, FreeMonoid.ofList v) =
      if u.length + v.length = d then Ass.coeff u Φ * Ass.coeff v Φ else 0 := by
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  have key : ∀ p : ℕ × ℕ, p ≠ (u.length, v.length) →
      (FreeAlgebra.basisFreeMonoid K X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart K X) p.2 Φ) (FreeMonoid.ofList v) *
        (FreeAlgebra.basisFreeMonoid K X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart K X) p.1 Φ) (FreeMonoid.ofList u) =
        0 := by
    intro p hp
    by_cases h1 : u.length = p.1
    · have h2 : v.length ≠ p.2 := fun h2 => hp (Prod.ext h1.symm h2.symm)
      rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem p.2 Φ)
        (w := FreeMonoid.ofList v) h2, zero_mul]
    · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem p.1 Φ)
        (w := FreeMonoid.ofList u) h1, mul_zero]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (u.length, v.length) (fun p _ hp => key p hp)
      (fun hnot => absurd (Finset.mem_antidiagonal.2 rfl) hnot), mul_comm]
    rfl
  · refine Finset.sum_eq_zero fun p hp => key p ?_
    rintro rfl
    exact h (Finset.mem_antidiagonal.1 hp)

/-- The two descriptions of a group-like series agree. For a series in noncommuting variables
over a field, the shuffle relations of `KV.Ass.IsGroupLike` say the same as
`Associator.IsGroupLike`, the identity `Δ Φ = Φ ⊗ Φ` read degree by degree for the coproduct
of the free algebra with primitive variables. -/
theorem Ass.isGroupLike_iff_comul (Φ : Ass K X) :
    Ass.IsGroupLike Φ ↔ Associator.IsGroupLike Φ := by
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨?_, fun d => ?_⟩
    · classical
      apply (FreeAlgebra.basisFreeMonoid K X).repr.injective
      ext w
      by_cases hw : w = 1
      · subst hw
        rw [one_eq_basis, Module.Basis.repr_self, Finsupp.single_eq_same]
        exact h0
      · rw [one_eq_basis, Module.Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm hw)]
        refine FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem 0 Φ) ?_
        intro h
        exact hw (FreeMonoid.length_eq_zero.1 h)
    · apply ((FreeAlgebra.basisFreeMonoid K X).tensorProduct
        (FreeAlgebra.basisFreeMonoid K X)).repr.injective
      ext ⟨u, v⟩
      rw [show u = FreeMonoid.ofList (FreeMonoid.toList u) from rfl,
        show v = FreeMonoid.ofList (FreeMonoid.toList v) from rfl,
        Ass.repr_freeComul_component, Ass.repr_sum_component_tmul, hs]
  · intro h
    refine ⟨?_, fun u v => ?_⟩
    · rw [Ass.coeff_eq_repr_component]
      have h0 : GradedCompletion.component (FreeAlgebra.gradedPart K X) ([] : List X).length Φ =
          1 := h.component_zero
      rw [h0, one_eq_basis, Module.Basis.repr_self]
      exact Finsupp.single_eq_same
    · have h1 := congrArg
        (fun T => ((FreeAlgebra.basisFreeMonoid K X).tensorProduct
          (FreeAlgebra.basisFreeMonoid K X)).repr T (FreeMonoid.ofList u, FreeMonoid.ofList v))
        (h.comul_component (u.length + v.length))
      simp only [Ass.repr_freeComul_component, Ass.repr_sum_component_tmul, if_pos] at h1
      exact h1.symm

/-! ### The inversion relation -/

/-- Renaming the variables of a word renames its letters. -/
private theorem lift_ι_basis (s : X → X) (w : FreeMonoid X) :
    (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x)) (FreeAlgebra.basisFreeMonoid K X w) =
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.map s w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [FreeAlgebra.basisFreeMonoid_apply]
  | of_mul x w ih =>
    rw [← FreeAlgebra.basisFreeMonoid_mul, map_mul, ih, map_mul,
      ← FreeAlgebra.basisFreeMonoid_mul]
    simp [FreeAlgebra.basisFreeMonoid_apply]

/-- Renaming the variables keeps the degree. -/
private theorem lift_ι_mem_gradedPart (s : X → X) {d : ℕ} {a : FreeAlgebra K X}
    (ha : a ∈ FreeAlgebra.gradedPart K X d) :
    (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x)) a ∈ FreeAlgebra.gradedPart K X d := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = d := hw
    rw [lift_ι_basis]
    have h := FreeAlgebra.basisFreeMonoid_mem_gradedPart (K := K) (FreeMonoid.map s w)
    have hl : (FreeMonoid.map s w).length = d := by
      rw [← hw]
      exact List.length_map _
    rwa [hl] at h
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha

/-- The term of degree `e` of a series in which the variables are renamed: rename the variables
in the term of degree `e`. -/
theorem Ass.component_subst_gen (s : X → X) (Φ : Ass K X) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) e
        (Ass.subst (fun x => Ass.gen (s x)) Φ) =
      (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x))
        (GradedCompletion.component (FreeAlgebra.gradedPart K X) e Φ) := by
  classical
  have hb : (fun x : X => (Ass.gen (s x) : Ass K X) -
      algebraMap K (Ass K X) (Ass.coeff [] (Ass.gen (s x) : Ass K X))) =
      fun x => Ass.gen (s x) := by
    funext x
    rw [Ass.coeff_gen, if_neg (by simp), map_zero, sub_zero]
  have hφ : FreeAlgebra.lift K (fun x : X => (Ass.gen (s x) : Ass K X)) =
      (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).comp
        (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x)) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp
  change GradedCompletion.component _ e (Ass.sum fun d =>
    (FreeAlgebra.lift K fun x : X => (Ass.gen (s x) : Ass K X) -
      algebraMap K (Ass K X) (Ass.coeff [] (Ass.gen (s x) : Ass K X)))
      (GradedCompletion.component _ d Φ)) = _
  rw [Ass.component_sum, hb, hφ]
  simp only [AlgHom.comp_apply]
  rw [Finset.sum_eq_single e]
  · rw [Ass.component_lift_gen_of_mem (lift_ι_mem_gradedPart s (Ass.component_mem e Φ)),
      if_pos rfl]
  · intro d _ hd
    rw [Ass.component_lift_gen_of_mem (lift_ι_mem_gradedPart s (Ass.component_mem d Φ)),
      if_neg (Ne.symm hd)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self e)) h

/-- The value `Φ(A, B)` of a series at its own variables, as `Associator.eval` gives it, is the
series. -/
theorem Ass.eval_ι_ι (Φ : Ass K (Fin 2)) :
    Associator.eval Φ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) =
      (Φ : PowerSeries (FreeAlgebra K (Fin 2))) := by
  have h : FreeAlgebra.lift K ![FreeAlgebra.ι K (0 : Fin 2), FreeAlgebra.ι K (1 : Fin 2)] =
      AlgHom.id K (FreeAlgebra K (Fin 2)) := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  ext e
  rw [Associator.eval, PowerSeries.coeff_map, h]
  rfl

/-- The value `Φ(B, A)`, as `Associator.eval` gives it, is the series with its two variables
exchanged, as `KV.Ass.subst` gives it. -/
theorem Ass.eval_ι_ι_swap (Φ : Ass K (Fin 2)) :
    Associator.eval Φ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) =
      ((Ass.subst ![Ass.gen 1, Ass.gen 0] Φ : Ass K (Fin 2)) :
        PowerSeries (FreeAlgebra K (Fin 2))) := by
  have hb : (![Ass.gen 1, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun x => Ass.gen ((![1, 0] : Fin 2 → Fin 2) x) := by
    funext x
    fin_cases x <;> rfl
  have h : FreeAlgebra.lift K ![FreeAlgebra.ι K (1 : Fin 2), FreeAlgebra.ι K (0 : Fin 2)] =
      FreeAlgebra.lift K fun x => FreeAlgebra.ι K ((![1, 0] : Fin 2 → Fin 2) x) := by
    apply FreeAlgebra.hom_ext
    funext x
    fin_cases x <;> simp
  ext e
  rw [Associator.eval, PowerSeries.coeff_map, h, hb]
  exact (Ass.component_subst_gen ![1, 0] Φ e).symm

/-- The two ways of writing the inversion relation agree: `Φ(B, A) Φ(A, B) = 1` as
`KV.IsDrinfeldAssociator` writes it, with `KV.Ass.subst`, is the relation `swap_mul` of
`Associator.IsDrinfeldAssociator`, written with `Associator.eval`. -/
theorem Ass.subst_swap_mul_eq_one_iff (Φ : Ass K (Fin 2)) :
    Ass.subst ![Ass.gen 1, Ass.gen 0] Φ * Φ = 1 ↔
      Associator.eval Φ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) *
        Associator.eval Φ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 := by
  rw [Ass.eval_ι_ι, Ass.eval_ι_ι_swap, ← Subalgebra.coe_mul]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- The value at operators of a series in which the variables are renamed: rename the
operators. -/
theorem Ass.opEval_subst_gen {Z : Type*} (s : X → X) (Φ : Ass K X)
    (N : X → Module.End K (Ass K Z)) :
    Ass.opEval (Ass.subst (fun x => Ass.gen (s x)) Φ) N = Ass.opEval Φ fun x => N (s x) := by
  have h : ∀ a : FreeAlgebra K X,
      FreeAlgebra.lift K N ((FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x)) a) =
        FreeAlgebra.lift K (fun x => N (s x)) a := by
    intro a
    have e : (FreeAlgebra.lift K N).comp (FreeAlgebra.lift K fun x => FreeAlgebra.ι K (s x)) =
        FreeAlgebra.lift K fun x => N (s x) := by
      apply FreeAlgebra.hom_ext
      funext x
      simp
    exact AlgHom.congr_fun e a
  unfold Ass.opEval
  congr 1
  funext e
  congr 1
  funext d
  rw [Ass.component_subst_gen, h]

/-- A series `Φ` with constant term `1` and `Ψ Φ = 1` also satisfies `Φ Ψ = 1`. -/
theorem Ass.mul_eq_one_comm_of_coeff_nil {Φ Ψ : Ass K X} (h0 : Ass.coeff [] Φ = 1)
    (h : Ψ * Φ = 1) : Φ * Ψ = 1 := by
  have hu : IsUnit Φ := by
    apply GradedCompletion.isUnit_of_component_zero_eq_one
    have h1 : Ass.coeff [] (Φ - 1) = 0 := by rw [map_sub, h0, Ass.coeff_one, if_pos rfl, sub_self]
    have h2 := Ass.component_zero_eq_zero_iff.mpr h1
    rw [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h2
    exact h2
  obtain ⟨u, rfl⟩ := hu
  have h1 : Ψ = ↑u⁻¹ := by
    calc Ψ = Ψ * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ↑u⁻¹ := by rw [← mul_assoc, h, one_mul]
  rw [h1, Units.mul_inv]

end KV
