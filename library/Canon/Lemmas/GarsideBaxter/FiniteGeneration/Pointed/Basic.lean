import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Skew primitive families over an abelian group and their braidings

Skew primitive elements that a group of group-like elements scales by characters have a diagonal
braiding `q i j = χ j (g i)`; its strings define the reflections and the braidings of Cartan type.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Datum`: degrees and characters, with their braiding.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily`: skew primitive elements of a bialgebra,
  diagonal under the group-like elements and independent over them.
* `GarsideBaxter.FiniteGeneration.Pointed.stringLength`, `reflect`: the length of the string of
  `j` along `i` and the reflected braiding.
* `GarsideBaxter.FiniteGeneration.Pointed.IsCartanBraiding`: a braiding of Cartan type.
* `GarsideBaxter.FiniteGeneration.Pointed.IsLargeBraiding`: all entries are roots of unity whose
  order has no prime divisor below eleven.
-/

noncomputable section

open TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- Degrees `g i` in an abelian group and characters `χ i` of it. -/
structure Datum (k Γ ι : Type*) [Field k] [CommGroup Γ] where
  /-- The degrees. -/
  g : ι → Γ
  /-- The characters. -/
  χ : ι → Γ →* kˣ

/-- The braiding `q i j = χ j (g i)` of a datum. -/
def Datum.braiding {k Γ ι : Type*} [Field k] [CommGroup Γ] (D : Datum k Γ ι) (i j : ι) : k :=
  (D.χ j (D.g i) : k)

/-- Skew primitive elements of a bialgebra, diagonal under a group of group-like elements and
independent over it. -/
structure SkewFamily (k A Γ ι : Type*) [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
    extends Datum k Γ ι where
  /-- The group-like elements. -/
  group : Γ →* A
  /-- They are group-like. -/
  isGroupLikeElem : ∀ a, IsGroupLikeElem k (group a)
  /-- The skew primitive elements. -/
  x : ι → A
  /-- `Δ (x i) = x i ⊗ 1 + g i ⊗ x i`. -/
  comul_x : ∀ i, Coalgebra.comul (x i) = x i ⊗ₜ[k] 1 + group (g i) ⊗ₜ x i
  /-- The action of the group. -/
  group_mul_x : ∀ a i, group a * x i = (χ i a : k) • (x i * group a)
  /-- Independence over the group. -/
  linearIndependent :
    LinearIndependent k (Sum.elim group fun p : Γ × ι => group p.1 * x p.2)

variable {k ι : Type*} [Field k]

/-- The length of the string of `j` along `i`: the least `n` with `(n + 1)` quantum zero or
`q i i ^ n * q i j * q j i = 1`. -/
def stringLength (q : ι → ι → k) (i j : ι) : ℕ :=
  sInf {n | ∑ r ∈ Finset.range (n + 1), q i i ^ r = 0 ∨ q i i ^ n * (q i j * q j i) = 1}

variable [DecidableEq ι]

/-- The new basis of the reflection at `i`, in the old one. -/
def reflectBasis (q : ι → ι → k) (i j : ι) : ι → ℤ :=
  if j = i then -Pi.single i 1 else Pi.single j 1 + (stringLength q i j : ℤ) • Pi.single i 1

variable [Fintype ι]

/-- The bicharacter of a braiding. -/
def bichar (q : ι → ι → k) (v w : ι → ℤ) : k :=
  ∏ a, ∏ b, q a b ^ (v a * w b)

/-- The braiding reflected at `i`. -/
def reflect (q : ι → ι → k) (i : ι) (a b : ι) : k :=
  bichar q (reflectBasis q i a) (reflectBasis q i b)

omit [DecidableEq ι] [Fintype ι]

/-- A braiding of Cartan type with the given matrix. -/
structure IsCartanBraiding (q : ι → ι → k) (a : Matrix ι ι ℤ) : Prop where
  /-- The diagonal. -/
  diag : ∀ i, a i i = 2
  /-- Off the diagonal. -/
  off_diag : ∀ i j, i ≠ j → a i j ≤ 0
  /-- Two entries vanish together. -/
  eq_zero : ∀ i j, a i j = 0 → a j i = 0
  /-- The braiding on an edge. -/
  edge : ∀ i j, q i j * q j i = q i i ^ a i j

/-- All entries are roots of unity of an order without prime divisors below eleven. -/
def IsLargeBraiding (q : ι → ι → k) : Prop :=
  ∃ e : ℕ, 0 < e ∧ (∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ e) ∧ ∀ i j, q i j ^ e = 1

end GarsideBaxter.FiniteGeneration.Pointed
