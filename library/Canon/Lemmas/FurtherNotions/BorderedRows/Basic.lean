/-
Composites of linear maps that are given by their values on generators.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linear maps given on generators

A linear map between two free modules is given by its values on the generators, each a finite sum
of generators: by a matrix with finite rows.  This file has the calculus of the product of such
matrices, which is the composite of the maps, in the order of application.

## Main definitions

* `FurtherNotions.rowMul f g`: first `f`, then `g`.
* `FurtherNotions.rowOne`: the identity.
* `FurtherNotions.rowIdem p i`: the projection to the generators with label `i`.
* `FurtherNotions.matrixRows m`: the map of a table of entries with finitely many columns.

## Main results

* `FurtherNotions.rowMul_assoc`: the product is associative.
* `FurtherNotions.rowMul_apply_eq_sum`: its entries, if the generators in the middle are finite in
  number.
-/

namespace FurtherNotions

variable {R : Type*} [CommSemiring R] {G G' G'' G''' : Type*}

/-- The product of two matrices with finite rows: first `f` and then `g`, extended linearly. -/
noncomputable def rowMul (f : G → G' →₀ R) (g : G' → G'' →₀ R) (x : G) : G'' →₀ R :=
  Finsupp.linearCombination R g (f x)

/-- The identity as a matrix with finite rows. -/
noncomputable def rowOne (x : G) : G →₀ R :=
  Finsupp.single x 1

/-- The entries of the identity. -/
theorem rowOne_apply [DecidableEq G] (x y : G) :
    (rowOne x : G →₀ R) y = if x = y then 1 else 0 :=
  Finsupp.single_apply

/-- The entries of a product. -/
theorem rowMul_apply (f : G → G' →₀ R) (g : G' → G'' →₀ R) (x : G) (z : G'') :
    rowMul f g x z = (f x).sum fun y c => c * g y z := by
  simp [rowMul, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]

/-- The entries of a product, if the generators in the middle are finite in number. -/
theorem rowMul_apply_eq_sum [Fintype G'] (f : G → G' →₀ R) (g : G' → G'' →₀ R) (x : G) (z : G'') :
    rowMul f g x z = ∑ y, f x y * g y z := by
  rw [rowMul_apply, Finsupp.sum_fintype _ _ fun y => zero_mul _]

/-- An entry of a product that does not vanish passes through some generator. -/
theorem exists_of_rowMul_ne_zero {f : G → G' →₀ R} {g : G' → G'' →₀ R} {x : G} {z : G''}
    (h : rowMul f g x z ≠ 0) : ∃ y, f x y ≠ 0 ∧ g y z ≠ 0 := by
  rw [rowMul_apply] at h
  obtain ⟨y, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

/-- The identity is a left unit. -/
@[simp]
theorem rowOne_rowMul (g : G → G' →₀ R) : rowMul rowOne g = g :=
  funext fun x => by simp [rowMul, rowOne]

/-- The identity is a right unit. -/
@[simp]
theorem rowMul_rowOne (f : G → G' →₀ R) : rowMul f rowOne = f :=
  funext fun x => by
    simp [rowMul, rowOne, Finsupp.linearCombination_apply, Finsupp.smul_single]

/-- The product with zero in front. -/
@[simp]
theorem zero_rowMul (g : G' → G'' →₀ R) : rowMul (0 : G → G' →₀ R) g = 0 :=
  funext fun _ => map_zero _

/-- The product with zero behind. -/
@[simp]
theorem rowMul_zero (f : G → G' →₀ R) : rowMul f (0 : G' → G'' →₀ R) = 0 :=
  funext fun x => Finsupp.linearCombination_zero_apply _ (f x)

/-- The product is additive in the first factor. -/
theorem add_rowMul (f₁ f₂ : G → G' →₀ R) (g : G' → G'' →₀ R) :
    rowMul (f₁ + f₂) g = rowMul f₁ g + rowMul f₂ g :=
  funext fun _ => map_add _ _ _

/-- The product is additive in the second factor. -/
theorem rowMul_add (f : G → G' →₀ R) (g₁ g₂ : G' → G'' →₀ R) :
    rowMul f (g₁ + g₂) = rowMul f g₁ + rowMul f g₂ :=
  funext fun x => by
    simp [rowMul, Finsupp.linearCombination_apply, Finsupp.sum_add]

/-- The product with a given first factor, as a homomorphism. -/
noncomputable def rowMulHom (f : G → G' →₀ R) : (G' → G'' →₀ R) →+ (G → G'' →₀ R) where
  toFun := rowMul f
  map_zero' := rowMul_zero f
  map_add' := rowMul_add f

/-- The product commutes with finite sums in the first factor. -/
theorem sum_rowMul {α : Type*} (s : Finset α) (f : α → G → G' →₀ R) (g : G' → G'' →₀ R) :
    rowMul (∑ a ∈ s, f a) g = ∑ a ∈ s, rowMul (f a) g :=
  funext fun x => by simp [rowMul, Finset.sum_apply]

/-- The product commutes with finite sums in the second factor. -/
theorem rowMul_sum {α : Type*} (s : Finset α) (f : G → G' →₀ R) (g : α → G' → G'' →₀ R) :
    rowMul f (∑ a ∈ s, g a) = ∑ a ∈ s, rowMul f (g a) :=
  map_sum (rowMulHom f) g s

/-- The product is associative. -/
theorem rowMul_assoc (f : G → G' →₀ R) (g : G' → G'' →₀ R) (h : G'' → G''' →₀ R) :
    rowMul (rowMul f g) h = rowMul f (rowMul g h) :=
  funext fun x => Finsupp.linearCombination_linearCombination (R := R) h g (f x)

/-- The map of a table of entries with finitely many columns. -/
noncomputable def matrixRows [Finite G'] (m : G → G' → R) (x : G) : G' →₀ R :=
  Finsupp.equivFunOnFinite.symm (m x)

/-- The entries of the map of a table. -/
@[simp]
theorem matrixRows_apply [Finite G'] (m : G → G' → R) (x : G) (y : G') :
    matrixRows m x y = m x y :=
  rfl

section Idempotents

variable {I : Type*} [DecidableEq I] (p : G → I) (q : G' → I) (i : I)

/-- The projection to the generators with a given label. -/
noncomputable def rowIdem (x : G) : G →₀ R :=
  if p x = i then Finsupp.single x 1 else 0

/-- A projection in front keeps the rows with the label. -/
theorem rowIdem_rowMul_apply (f : G → G' →₀ R) (x : G) (y : G') :
    rowMul (rowIdem p i) f x y = if p x = i then f x y else 0 := by
  rw [rowMul, rowIdem]
  split_ifs <;> simp

/-- A projection behind keeps the columns with the label. -/
theorem rowMul_rowIdem_apply (f : G → G' →₀ R) (x : G) (y : G') :
    rowMul f (rowIdem q i) x y = if q y = i then f x y else 0 := by
  classical
  rw [rowMul_apply, Finsupp.sum, Finset.sum_eq_single y]
  · rw [rowIdem]
    split_ifs <;> simp
  · intro z _ hz
    rw [rowIdem]
    split_ifs <;> simp [hz]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- A map that keeps the labels commutes with the projections. -/
theorem rowIdem_rowMul_comm {f : G → G' →₀ R} (h : ∀ x y, f x y ≠ 0 → p x = q y) :
    rowMul (rowIdem p i) f = rowMul f (rowIdem q i) := by
  ext x y
  rw [rowIdem_rowMul_apply, rowMul_rowIdem_apply]
  by_cases hf : f x y = 0
  · simp [hf]
  · rw [h x y hf]

end Idempotents

end FurtherNotions
