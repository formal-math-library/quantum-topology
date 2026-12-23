/-
Families of potential functions of sublinks as exponential sums.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Families of potential functions of sublinks

The potential function of a link, in the variables `x = exp (u / 2)`, is a finite sum
`∑ c exp (v · u)` with rational exponent vectors `v`, divided by `2 sinh (u / 2)` for a knot.  Such
a sum is an element of `AddMonoidAlgebra ℤ (ι → ℚ)`, the exponential series of which has the
coefficient `Lescop.expCoeff p α` at the multi-index `α`.

A `Lescop.PotentialFamily e` gives these sums for all the sublinks of a link with linking matrix
`e`, tied by the relations of Torres with their signs.  A `Lescop.TwistData` ties the families of
a link with an unknotted component `U` of framing `ε` and of the link that surgery on `U` leaves:
off the diagonal the new linking matrix is `e - ε l lᵀ`, `l` the linking numbers with `U`, and the
potential functions correspond under the change of meridians.

## Main definitions

* `Lescop.expCoeff`, `Lescop.bracket`, `Lescop.denominator`: the arithmetic of exponential sums.
* `Lescop.PotentialFamily`, `Lescop.TwistData`: the relations.
* `Lescop.linkZeta`, `Lescop.PotentialFamily.zeta`: the coefficients `ζ`.
-/

noncomputable section

namespace Lescop

variable {ι : Type*}

/-- The coefficient at the multi-index `α` of the exponential series `∑ c exp (v · u)` of a sum
with exponents in `ι → ℚ`. -/
def expCoeff [Fintype ι] (p : AddMonoidAlgebra ℤ (ι → ℚ)) (α : ι → ℕ) : ℚ :=
  p.coeff.sum fun v c => (c : ℚ) * ∏ i, v i ^ α i / ((α i).factorial : ℚ)

/-- The sum `exp (v · u / 2) - exp (-v · u / 2)`. -/
def bracket (v : ι → ℚ) : AddMonoidAlgebra ℤ (ι → ℚ) :=
  AddMonoidAlgebra.single ((1 / 2 : ℚ) • v) 1 - AddMonoidAlgebra.single (-((1 / 2 : ℚ) • v)) 1

/-- The vector with entry `1` on the set `J` and `0` off it. -/
def indicatorVector [DecidableEq ι] (J : Finset ι) : ι → ℚ := fun i => if i ∈ J then 1 else 0

/-- The denominator of the potential function of the sublink on `J`: `2 sinh (u / 2)` for a knot
and `1` otherwise. -/
def denominator [DecidableEq ι] (J : Finset ι) : AddMonoidAlgebra ℤ (ι → ℚ) :=
  if J.card = 1 then bracket (indicatorVector J) else 1

/-- The linking numbers of the component `i` with the components in `J`, as a vector. -/
def linkVector [DecidableEq ι] (e : Matrix ι ι ℤ) (i : ι) (J : Finset ι) : ι → ℚ :=
  fun j => if j ∈ J then (e i j : ℚ) else 0

/-- The sum with the variable `i` set to zero. -/
def setZero [DecidableEq ι] (i : ι) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    AddMonoidAlgebra ℤ (ι → ℚ) :=
  AddMonoidAlgebra.mapDomain (fun v => Function.update v i 0) p

/-- The numerators of the potential functions of all the sublinks of a link with linking matrix
`e`: the sum of the sublink on `J` involves the variables in `J` only, that of a knot is symmetric
with total `1`, and setting a variable to zero gives the relation of Torres. -/
structure PotentialFamily [DecidableEq ι] (e : Matrix ι ι ℤ) where
  /-- The numerator of the potential function of the sublink on a set of components. -/
  poly : Finset ι → AddMonoidAlgebra ℤ (ι → ℚ)
  /-- The sublink on `J` has the variables in `J` only. -/
  supported : ∀ J, ∀ v ∈ (poly J).coeff.support, ∀ i ∉ J, v i = 0
  /-- The numerator of a knot is `1` at the origin. -/
  total : ∀ i, ((poly {i}).coeff.sum fun _ c => c) = 1
  /-- The numerator of a knot is symmetric. -/
  symmetric : ∀ i, AddMonoidAlgebra.mapDomain (fun v => -v) (poly {i}) = poly {i}
  /-- The relation of Torres. -/
  torres : ∀ (J : Finset ι) (i : ι), i ∉ J → J.Nonempty →
    setZero i (poly (insert i J)) * denominator J = bracket (linkVector e i J) * poly J

/-- Lescop's `ζ` read from the numerator `p` of the potential function of the sublink on `J`: for
a knot half the second derivative less `1 / 24`, otherwise `(-1)^(|J| - 1)` times the coefficient
of the product of all the variables. -/
def linkZeta [Fintype ι] [DecidableEq ι] (J : Finset ι) (p : AddMonoidAlgebra ℤ (ι → ℚ)) : ℚ :=
  if J.card = 1 then expCoeff p (fun i => if i ∈ J then 2 else 0) - 1 / 24
  else (-1) ^ (J.card - 1) * expCoeff p (fun i => if i ∈ J then 1 else 0)

/-- The coefficient `ζ` of the sublink on `J`. -/
def PotentialFamily.zeta [Fintype ι] [DecidableEq ι] {e : Matrix ι ι ℤ} (F : PotentialFamily e)
    (J : Finset ι) : ℚ :=
  linkZeta J (F.poly J)

/-- The matrix of a link with one more component `none`, of framing `ε` and linking numbers `l`. -/
def consMatrix (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ) : Matrix (Option ι) (Option ι) ℤ
  | none, none => ε
  | none, some j => l j
  | some i, none => l i
  | some i, some j => e i j

/-- The matrix of a link with an auxiliary knot `none` that links every component once. -/
def auxMatrix (e : Matrix ι ι ℤ) : Matrix (Option ι) (Option ι) ℤ :=
  consMatrix e (fun _ => 1) 0

/-- The linking numbers with an unknot that the auxiliary knot `none` links once. -/
def auxVector (l : ι → ℤ) : Option ι → ℤ := fun i => i.elim 1 l

/-- The linking matrix that surgery on an unknot of framing `ε` with linking numbers `l` leaves. -/
def blowDownMatrix (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ) : Matrix ι ι ℤ :=
  fun i j => e i j - ε * l i * l j

/-- The change of exponents under the twist along the component `none`. -/
def twistExponent (l : ι → ℤ) (ε : ℤ) (v : Option ι → ℚ) : ι → ℚ :=
  fun i => v (some i) - ε * l i * v none

/-- The potential families of a link with an unknot `none` of framing `ε` and linking numbers `l`
and of the link after surgery on it, with the change of meridians: the target function times
`2 sinh (s / 2)`, `s` the linking form of `l`, is the source function at `(-ε s, u)`. -/
structure TwistData [DecidableEq ι] (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ) where
  /-- The family of the link with the unknot. -/
  source : PotentialFamily (consMatrix e l ε)
  /-- The family of the link after surgery. -/
  target : PotentialFamily (blowDownMatrix e l ε)
  /-- The change of meridians, with its sign. -/
  twist : ∀ J : Finset ι, J.Nonempty →
    bracket (fun i => if i ∈ J then (l i : ℚ) else 0) * target.poly J =
      denominator J *
        AddMonoidAlgebra.mapDomain (twistExponent (fun i => if i ∈ J then l i else 0) ε)
          (source.poly J.insertNone)

end Lescop
