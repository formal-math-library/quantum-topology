import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The identities of a Lie superalgebra for a supercommutator

Let `A` be an associative algebra with two submodules `p 0` (even) and `p 1` (odd), indexed by
`ZMod 2`, and let `b` be a bilinear map that is the supercommutator on homogeneous elements:
`b x y = x * y - (-1)^(i j) y * x` for `x ∈ p i` and `y ∈ p j`.  If the product adds degrees, then
`b` adds degrees, is super-antisymmetric and satisfies the super Jacobi identity.  These are the
three axioms of a Lie superalgebra, so the lemmas turn an associative superalgebra into one.
-/

open scoped BigOperators

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem ZMod.two_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {p : ZMod 2 → Submodule R A} {b : A →ₗ[R] A →ₗ[R] A}

/-- If the product adds degrees, so does a supercommutator. -/
theorem superBracket_mem
    (hmul : ∀ (i j : ZMod 2) (x y : A), x ∈ p i → y ∈ p j → x * y ∈ p (i + j))
    (hb : ∀ (i j : ZMod 2) (x y : A), x ∈ p i → y ∈ p j →
      b x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x))
    {i j : ZMod 2} {x y : A} (hx : x ∈ p i) (hy : y ∈ p j) : b x y ∈ p (i + j) := by
  rw [hb i j x y hx hy]
  refine Submodule.sub_mem _ (hmul i j x y hx hy) (Submodule.smul_mem _ _ ?_)
  rw [add_comm]
  exact hmul j i y x hy hx

/-- A supercommutator is super-antisymmetric. -/
theorem superBracket_skew
    (hb : ∀ (i j : ZMod 2) (x y : A), x ∈ p i → y ∈ p j →
      b x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x))
    {i j : ZMod 2} {x y : A} (hx : x ∈ p i) (hy : y ∈ p j) :
    b x y = -((-1 : R) ^ (i.val * j.val) • b y x) := by
  rw [hb i j x y hx hy, hb j i y x hy hx]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp [ZMod.val_one]

/-- A supercommutator satisfies the super Jacobi identity, if the product adds degrees. -/
theorem superBracket_jacobi
    (hmul : ∀ (i j : ZMod 2) (x y : A), x ∈ p i → y ∈ p j → x * y ∈ p (i + j))
    (hb : ∀ (i j : ZMod 2) (x y : A), x ∈ p i → y ∈ p j →
      b x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x))
    {i j k : ZMod 2} {x y z : A} (hx : x ∈ p i) (hy : y ∈ p j) (hz : z ∈ p k) :
    (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
      (-1 : R) ^ (i.val * j.val) • b y (b z x) = 0 := by
  have hyz := superBracket_mem hmul hb hy hz
  have hxy := superBracket_mem hmul hb hx hy
  have hzx := superBracket_mem hmul hb hz hx
  rw [hb _ _ _ _ hx hyz, hb _ _ _ _ hz hxy, hb _ _ _ _ hy hzx, hb _ _ _ _ hy hz,
    hb _ _ _ _ hx hy, hb _ _ _ _ hz hx]
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
    simp [ZMod.val_one, h11, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] <;> abel
