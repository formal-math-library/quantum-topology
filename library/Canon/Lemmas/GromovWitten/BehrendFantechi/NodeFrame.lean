/-
Coordinates at the points of a fibre of a family of curves.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Coordinates at the points of a fibre

Let `R` be the functions on a family of curves over the spectrum of `A`.  At a smooth point of a
fibre there is a function that vanishes there and generates the functions that do, up to higher
order and up to functions that vanish on the fibre.  At a node of a fibre there are two functions
`s` and `w` that vanish there and generate the functions that do, up to higher order and up to
functions that vanish on the fibre, such that `w² = s²` on the fibre up to third order, and such
that `s` vanishes on no branch.

## Main definitions

* `GromovWitten.IsFibreCoordinate A x s`: a coordinate at a smooth point.
* `GromovWitten.IsNodeFrame A x s w`: coordinates at a node.
-/

namespace GromovWitten

variable (A : Type) {R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℂ R]

/-- The ideal of the fibre through a point. -/
def fibreIdeal (x : R →ₐ[ℂ] ℂ) : Ideal R :=
  (RingHom.ker (x.toRingHom.comp (algebraMap A R))).map (algebraMap A R)

/-- The function `s` is a **coordinate at the smooth point** `x` of a fibre. -/
structure IsFibreCoordinate (x : R →ₐ[ℂ] ℂ) (s : R) : Prop where
  apply_eq_zero : x s = 0
  exists_sub_mem (r : R) : ∃ a : ℂ,
    r - algebraMap ℂ R (x r) - a • s ∈ RingHom.ker x ^ 2 ⊔ fibreIdeal A x
  exists_mul_mem (r : R) : s * r ∈ fibreIdeal A x → ∃ u, x u ≠ 0 ∧ u * r ∈ fibreIdeal A x

/-- The functions `s` and `w` are **coordinates at the node** `x` of a fibre. -/
structure IsNodeFrame (x : R →ₐ[ℂ] ℂ) (s w : R) : Prop where
  apply_fst : x s = 0
  apply_snd : x w = 0
  exists_sub_mem (r : R) : ∃ a b : ℂ,
    r - algebraMap ℂ R (x r) - a • s - b • w ∈ RingHom.ker x ^ 2 ⊔ fibreIdeal A x
  eq_zero_of_mem (a b : ℂ) : a • s + b • w ∈ RingHom.ker x ^ 2 ⊔ fibreIdeal A x → a = 0 ∧ b = 0
  sq_sub_sq_mem : w ^ 2 - s ^ 2 ∈ RingHom.ker x ^ 3 ⊔ fibreIdeal A x
  exists_mul_mem (r : R) : s * r ∈ fibreIdeal A x → ∃ u, x u ≠ 0 ∧ u * r ∈ fibreIdeal A x

end GromovWitten
