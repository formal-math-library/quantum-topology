/-
Tubes about closed curves in a page that bound discs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple
import Canon.Lemmas.FurtherProofs.ContactClass.NullPush

/-!
# Rings in a page

A closed curve in a page of an open book has tubes in which the angle of the book is that of a
rotation across the pages.  If the curve crosses one strip of the page, the tube can be chosen so
that the page meets it in the coordinates of the strip.  When the curve, pushed off the page, bounds
a disc off itself, the tube does not depend on the curve up to a diffeomorphism.

## Main definitions

* `FurtherProofs.ContactClass.IsNullTube o Λ`: a positive tube about a closed curve that, pushed
  along the first direction of the tube, bounds a disc off itself.
* `FurtherProofs.ContactClass.IsPageRing o L ρ F i s₀ Λ`: such a tube about a curve in a page that
  crosses the strip `F i` at the value `s₀` of the first coordinate.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ}

/-- The map `Λ` is a positive tube about the simple closed curve `Λ (·, 0)`, which bounds a disc off
itself when it is pushed along the real direction of the tube. -/
structure IsNullTube (o : Manifold.Orientation (𝓡 3) M) (Λ : ℝ × ℂ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ
  periodic : ∀ β z, Λ (β + 2 * π, z) = Λ (β, z)
  injective : ∀ β β', Λ (β, 0) = Λ (β', 0) → ∃ k : ℤ, β - β' = k * (2 * π)
  positive : ∀ β, IsPositiveTriple o (Λ (β, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((1, 0) : ℝ × ℂ))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((0, 1) : ℝ × ℂ))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((0, Complex.I) : ℝ × ℂ))
  hasNullPush : HasNullPush fun p : ℝ × ℝ => Λ (p.1, (p.2 : ℂ))

/-- The null tube `Λ` lies about a curve in the page of angle `π` of the open book with binding `L`
and angle `ρ`.  Its real direction turns the pages, and its imaginary direction lies in the page.
The curve crosses the strip `F i` at the value `s₀` of the first coordinate, where the imaginary
direction is that of this coordinate, and misses the middle halves of the other strips. -/
structure IsPageRing (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) (ρ : M → ℂ)
    (F : Fin d → ℝ × ℝ → M) (i : Fin d) (s₀ : ℝ) (Λ : ℝ × ℂ → M) : Prop
    extends IsNullTube o Λ where
  notMem : ∀ β, Λ (β, 0) ∉ ⋃ i, range (L i)
  angle : ∀ᶠ z : ℂ in 𝓝 0, ∀ β, ρ (Λ (β, z)) = -Complex.exp (z.re * Complex.I)
  strip : ∀ᶠ y : ℝ in 𝓝 0, ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4),
    Λ (β, (y : ℂ) * Complex.I) = F i (s₀ + y, 2 * β)
  eq_of_mem : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), ∀ β, F j p = Λ (β, 0) →
    j = i ∧ p.1 = s₀

end FurtherProofs.ContactClass
