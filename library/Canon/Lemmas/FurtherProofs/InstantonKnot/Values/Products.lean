/-
Products of a surface with the circle, with a curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Products of a surface with the circle

A closed 3-manifold with a free rotation, whose surface meets each orbit once, is the product of its
surface and the circle.  The bundle may be odd on a torus of orbits.

## Main definitions

* `InstantonKnot.Marked.IsRotation A act`: the rotation of a product.
* `InstantonKnot.Marked.IsProductOf A g`: products with a surface of genus `g`.
* `InstantonKnot.Marked.IsTwistedProduct A g`: products with a bundle which is odd on a torus of
  orbits.
* `InstantonKnot.Marked.HasSurface A g`: a surface of genus `g` in the class of the given one.
* `InstantonKnot.Marked.IsSimilar A B`: the manifolds, surfaces and curves agree.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked

/-- The circle acts freely on `A`, and the surface of `A` meets each orbit once. -/
structure IsRotation (A : Marked) (act : Circle → A.Y → A.Y) : Prop
    extends IsFreeCircleAction act univ where
  surface_act : ∀ c y, A.surface (act c y) = c * A.surface y

/-- The manifold `A` is the product of its surface, of genus `g`, and the circle. -/
def IsProductOf (A : Marked) (g : ℕ) : Prop :=
  IsOddSurface A.curve A.surface g ∧ ∃ act, A.IsRotation act

/-- The manifold `A` is the product of its surface, of genus `g`, and the circle, and the bundle is
odd on a torus of orbits. -/
def IsTwistedProduct (A : Marked) (g : ℕ) : Prop :=
  IsOddSurface A.curve A.surface g ∧ ∃ act, A.IsRotation act ∧ ∃ τ, IsOddSurface A.curve τ 1 ∧
    ∀ c y, τ (act c y) = τ y

/-- There is a surface of genus `g` in the class of the surface of `A`. -/
def HasSurface (A : Marked) (g : ℕ) : Prop :=
  ∃ θ, SameClassOn univ A.surface θ ∧ IsOddSurface A.curve θ g

/-- A diffeomorphism carries `A` to `B`, with the classes of the surfaces and of the curves. -/
def IsSimilar (A B : Marked) : Prop :=
  ∃ f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y, A.orientation.Preserves B.orientation f ∧
    SameClassOn univ A.surface (B.surface ∘ f) ∧ BoundsModTwo (symmDiff (f '' A.curve) B.curve)

end FurtherProofs.InstantonKnot.Marked
