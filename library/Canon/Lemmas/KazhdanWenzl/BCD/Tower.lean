/-
Towers of algebras with the relations of Tuba and Wenzl and a conditional expectation.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Towers with the relations of orthogonal and symplectic type

The endomorphism algebras of the tensor powers of the generating object of a category of
orthogonal or symplectic type, and the quotients of the algebras `D_n(r, q)` by the radicals of
their Markov traces, form towers of algebras with a crossing and a cup over a cap at the top of
each level and a conditional expectation onto the level below. The parameters are kept in a
form that makes sense also at `q = ±1`, where the algebras are Brauer algebras: the loop value
`d` is a parameter of its own, tied to `r` and `q` by `r - r⁻¹ = (q - q⁻¹) (d - 1)`.

## Main definitions

* `TubaWenzl.Param`: the parameters, with `conj`, the eigenvalue of a step back, `shift` and
  `factor`, the rational functions of the recursion for the Jucys–Murphy elements, and `content`,
  the eigenvalue of a step that adds a box.
* `TubaWenzl.Tower`: the towers, with `Tower.jm`, the Jucys–Murphy elements `(L - 1) / (q - q⁻¹)`
  in a form without division, and `Tower.IsGenerated`, `Tower.IsNondegenerate`.
-/

namespace TubaWenzl

universe u v

/-- Parameters `q`, `r` and a loop value `d` tied by `r - r⁻¹ = (q - q⁻¹) (d - 1)`. For
`q = ±1` the number `d` is free and `r = ±1`. -/
structure Param (k : Type u) [Field k] where
  /-- The parameter of the Hecke quotient. -/
  q : kˣ
  /-- The inverse of the eigenvalue on the unit object. -/
  r : kˣ
  /-- The value of a closed loop. -/
  d : k
  /-- The loop value is not zero. -/
  d_ne : d ≠ 0
  /-- The relation between the three numbers. -/
  skein : (r : k) - (r : k)⁻¹ = ((q : k) - (q : k)⁻¹) * (d - 1)

namespace Param

variable {k : Type u} [Field k] (P : Param k)

/-- The number `q - q⁻¹`. -/
def eta : k := (P.q : k) - (P.q : k)⁻¹

/-- The eigenvalue of the step back along a step with eigenvalue `a`: `a'` with
`(1 + η a) (1 + η a') = r⁻²`. -/
def conj (a : k) : k := -(a + (P.r : k)⁻¹ * (P.d - 1)) / (1 + P.eta * a)

/-- The eigenvalue of the next step in the same row, after a step with eigenvalue `a`. -/
def right (a : k) : k := (P.q : k) + (P.q : k) ^ 2 * a

/-- The eigenvalue of the next step in the same column, after a step with eigenvalue `a`. -/
def below (a : k) : k := -(P.q : k)⁻¹ + ((P.q : k) ^ 2)⁻¹ * a

/-- The eigenvalues `a` and `c` of two successive steps are those of two adjacent boxes. -/
def Adjacent (a c : k) : Prop := c = P.right a ∨ c = P.below a

/-- The shift that turns the recursion of the generating functions into a multiplicative one. -/
def shift (u : k) : k :=
  (P.r : k)⁻¹ / (1 + P.eta * u) -
    (1 + P.eta * u) / (2 * u + P.eta * u ^ 2 + (P.r : k)⁻¹ * (P.d - 1))

/-- The factor of the recursion at a step with eigenvalue `a`. -/
def factor (a u : k) : k :=
  (u - a) ^ 2 * (u - P.right (P.conj a)) * (u - P.below (P.conj a)) /
    ((u - P.conj a) ^ 2 * (u - P.right a) * (u - P.below a))

/-- The eigenvalue of a step that adds a box of content `c`: the regular form of
`(q ^ (2 c) - 1) / (q - q⁻¹)`. -/
def content : ℤ → k
  | .ofNat n => (P.right)^[n] 0
  | .negSucc n => (P.below)^[n + 1] 0

end Param

variable {k : Type u} [Field k]

/-- A tower of algebras `A 0 → A 1 → ⋯` with, on top of each `A (m + 2)`, a crossing `g m` and
a cup over a cap `e m` that satisfy the relations of Tuba and Wenzl for the parameters `P`, and
with conditional expectations `cond m : A (m + 1) → A m`, not normalised. -/
structure Tower (P : Param k) (A : ℕ → Type v) [∀ n, Ring (A n)] [∀ n, Algebra k (A n)] where
  /-- The inclusion of a level in the next one. -/
  incl : ∀ n, A n →ₐ[k] A (n + 1)
  /-- The crossing on the last two strands. -/
  g : ∀ n, (A (n + 2))ˣ
  /-- The cup over a cap on the last two strands. -/
  e : ∀ n, A (n + 2)
  /-- The conditional expectation onto the level below. -/
  cond : ∀ n, A (n + 1) →ₗ[k] A n
  /-- The skein relation. -/
  skein : ∀ n, (g n : A (n + 2)) - ↑(g n)⁻¹ = P.eta • (1 - e n)
  e_mul_e : ∀ n, e n * e n = P.d • e n
  g_mul_e : ∀ n, (g n : A (n + 2)) * e n = (P.r : k)⁻¹ • e n
  e_mul_g : ∀ n, e n * (g n : A (n + 2)) = (P.r : k)⁻¹ • e n
  /-- The last crossing commutes with the level two steps below. -/
  commute_g : ∀ n (a : A n), Commute (g n : A (n + 2)) (incl (n + 1) (incl n a))
  commute_e : ∀ n (a : A n), Commute (e n) (incl (n + 1) (incl n a))
  braid : ∀ n, incl (n + 2) (g n) * (g (n + 1) : A (n + 3)) * incl (n + 2) (g n) =
    (g (n + 1) : A (n + 3)) * incl (n + 2) (g n) * (g (n + 1) : A (n + 3))
  e_g_e : ∀ n, e (n + 1) * incl (n + 2) (g n) * e (n + 1) = (P.r : k) • e (n + 1)
  e_g_e' : ∀ n, incl (n + 2) (e n) * (g (n + 1) : A (n + 3)) * incl (n + 2) (e n) =
    (P.r : k) • incl (n + 2) (e n)
  e_e_e : ∀ n, e (n + 1) * incl (n + 2) (e n) * e (n + 1) = e (n + 1)
  e_e_e' : ∀ n, incl (n + 2) (e n) * e (n + 1) * incl (n + 2) (e n) = incl (n + 2) (e n)
  g_g_e : ∀ n, incl (n + 2) (g n) * (g (n + 1) : A (n + 3)) * incl (n + 2) (e n) =
    e (n + 1) * incl (n + 2) (e n)
  g_g_e' : ∀ n, (g (n + 1) : A (n + 3)) * incl (n + 2) (g n) * e (n + 1) =
    incl (n + 2) (e n) * e (n + 1)
  e_g_g : ∀ n, incl (n + 2) (e n) * (g (n + 1) : A (n + 3)) * incl (n + 2) (g n) =
    incl (n + 2) (e n) * e (n + 1)
  e_g_g' : ∀ n, e (n + 1) * incl (n + 2) (g n) * (g (n + 1) : A (n + 3)) =
    e (n + 1) * incl (n + 2) (e n)
  cond_incl : ∀ n (a : A n), cond n (incl n a) = P.d • a
  cond_mul_left : ∀ n (a : A n) (x : A (n + 1)), cond n (incl n a * x) = a * cond n x
  cond_mul_right : ∀ n (x : A (n + 1)) (a : A n), cond n (x * incl n a) = cond n x * a
  cond_g : ∀ n, cond (n + 1) (g n) = (P.r : k) • 1
  cond_e : ∀ n, cond (n + 1) (e n) = 1
  e_mul_mul_e : ∀ n (x : A (n + 1)),
    e n * incl (n + 1) x * e n = incl (n + 1) (incl n (cond n x)) * e n
  cond_conj : ∀ n (x : A (n + 1)),
    cond (n + 1) ((g n : A (n + 2)) * incl (n + 1) x * ↑(g n)⁻¹) = incl n (cond n x)

namespace Tower

variable {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]
  (T : Tower P A)

/-- The Jucys–Murphy element of the last strand: `0` on one strand, and `g y g + g (1 - e)`
one strand higher. It is `(L - 1) / (q - q⁻¹)` for `L` the product of the crossings. -/
def jm : ∀ n, A (n + 1)
  | 0 => 0
  | n + 1 => (T.g n : A (n + 2)) * T.incl (n + 1) (jm n) * T.g n +
      (T.g n : A (n + 2)) * (1 - T.e n)

/-- The iterated expectation onto the bottom level. -/
def _root_.TubaWenzl.Tower.trace : ∀ n, A n →ₗ[k] A 0
  | 0 => LinearMap.id
  | n + 1 => Tower.trace n ∘ₗ T.cond n

/-- Each level is spanned by the products of the level below with one of `1`, the crossing and
the cup over a cap on the last two strands. -/
def IsGenerated : Prop :=
  Function.Surjective (T.incl 0) ∧ ∀ n, Submodule.span k
    {x : A (n + 2) | ∃ a b : A (n + 1),
      x = T.incl (n + 1) a * T.incl (n + 1) b ∨ x = T.incl (n + 1) a * T.g n * T.incl (n + 1) b ∨
        x = T.incl (n + 1) a * T.e n * T.incl (n + 1) b} = ⊤

/-- The trace is tracial and nondegenerate on every level, and the bottom level is the field. -/
def IsNondegenerate : Prop :=
  Function.Bijective (algebraMap k (A 0)) ∧ (∀ n (a b : A n), T.trace n (a * b) = T.trace n (b * a))
    ∧
    ∀ n (a : A n), (∀ b, T.trace n (a * b) = 0) → a = 0

end Tower

end TubaWenzl
