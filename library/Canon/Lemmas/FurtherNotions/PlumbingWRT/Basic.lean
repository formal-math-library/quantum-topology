/-
The coloured values of the unknot and of a ring around a strand, and self-linking numbers.
-/
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Values of the coloured links of a plumbing tree

The Kauffman bracket of the zero-framed link of a plumbing tree, coloured by Chebyshev polynomials,
is a product of two kinds of factors: the value of the coloured unknot, and the factor by which
a coloured ring around a coloured strand multiplies the bracket.

## Main definitions

* `FurtherNotions.PlumbingWRT.unknotValue A a`: the value `S_a(-A² - A⁻²)` of the unknot.
* `FurtherNotions.PlumbingWRT.ringValue A a b`: the factor `S_b(-(A^(2a+2) + A^(-(2a+2))))` of a ring
  of colour `b` around a strand of colour `a`.
* `FurtherNotions.PlumbingWRT.HasSelfLinking F f`: the self-linking numbers of the framed link `F` of
  space are `f`.
-/

open Polynomial

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {R : Type*} [CommRing R]

/-- The bracket `S_a(-A² - A⁻²)` of the zero-framed unknot coloured by the Chebyshev polynomial
`S_a`. -/
def unknotValue (A : Rˣ) (a : ℕ) : R :=
  (Chebyshev.S R a).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))

/-- The factor `S_b(-(A^(2a+2) + A^(-(2a+2))))` by which a zero-framed ring coloured by `S_b` around
a strand coloured by `S_a` multiplies the bracket. -/
def ringValue (A : Rˣ) (a b : ℕ) : R :=
  (Chebyshev.S R b).eval (-((A : R) ^ (2 * a + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * a + 2)))

/-- The components of the framed link `F` of space have the self-linking numbers `f`: the linking
number of the `i`-th component with its push-off along the field is `f i`, for all small
push-offs. -/
def HasSelfLinking {n : ℕ} (F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (f : Fin n → ℤ) :
    Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
    Knot.linkingIntegral (F.toFun i) (F.pushoff i ε) = 4 * Real.pi * f i

end FurtherNotions.PlumbingWRT
