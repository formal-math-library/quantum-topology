import Canon.Published2.HeisenbergGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Vectors, scalars and commutators in the Heisenberg group

The two components of an element of the Heisenberg group of a bilinear form, the law in terms of
them, and products of commutators.
-/

namespace Published2.HeisenbergGroup

open scoped commutatorElement

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V)

/-- The element `(v, s)` of the Heisenberg group. -/
def mk (v : V) (s : R) : HeisenbergGroup B :=
  (v, s)

/-- The vector of an element of the Heisenberg group. -/
def vector : HeisenbergGroup B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The scalar of an element of the Heisenberg group. -/
def scalar (x : HeisenbergGroup B) : R :=
  x.2

variable {B}

theorem ext {x y : HeisenbergGroup B} (h : vector B x = vector B y)
    (h' : scalar B x = scalar B y) : x = y :=
  Prod.ext h h'

@[simp]
theorem vector_mk (v : V) (s : R) : vector B (mk B v s) = Multiplicative.ofAdd v :=
  rfl

@[simp]
theorem scalar_mk (v : V) (s : R) : scalar B (mk B v s) = s :=
  rfl

@[simp]
theorem scalar_one : scalar B 1 = 0 :=
  rfl

theorem scalar_mul (x y : HeisenbergGroup B) :
    scalar B (x * y) =
      scalar B x + scalar B y + B (vector B x).toAdd (vector B y).toAdd :=
  rfl

theorem scalar_inv (x : HeisenbergGroup B) :
    scalar B x⁻¹ = -scalar B x + B (vector B x).toAdd (vector B x).toAdd :=
  rfl

/-- The commutator of two elements is the central element given by the commutator of the form. -/
theorem commutator_eq (x y : HeisenbergGroup B) :
    ⁅x, y⁆ = mk B 0 (B (vector B x).toAdd (vector B y).toAdd -
      B (vector B y).toAdd (vector B x).toAdd) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine ext ?_ ?_
  · simp [mul_comm]
  · simp only [scalar_mul, map_mul, vector_mk, scalar_mk, toAdd_mul, toAdd_ofAdd, map_zero,
      LinearMap.zero_apply, zero_add]
    abel

/-- A product of commutators. -/
theorem prod_commutator_eq {n : ℕ} (x y : Fin n → HeisenbergGroup B) :
    (List.ofFn fun i => ⁅x i, y i⁆).prod = mk B 0 (∑ i, (B (vector B (x i)).toAdd
      (vector B (y i)).toAdd - B (vector B (y i)).toAdd (vector B (x i)).toAdd)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, commutator_eq, Fin.sum_univ_succ]
    refine ext ?_ ?_
    · simp
    · simp [scalar_mul]

end Published2.HeisenbergGroup
