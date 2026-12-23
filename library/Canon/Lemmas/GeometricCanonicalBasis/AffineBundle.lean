import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bundles of affine spaces

A morphism of schemes is a bundle of affine spaces if it is, locally on the target, the projection
of an affine space.

## Main definitions

* `IsAffineBundle`: bundles of affine spaces with a given number of coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y X' Y' : Scheme.{u}} {a : X ⟶ Y} {e : ℕ}

/-- The morphism `a` is, near the point `y` of its target, the projection of an affine space with
`e` coordinates. -/
def IsAffineBundleAt (a : X ⟶ Y) (e : ℕ) (y : Y) : Prop :=
  ∃ (U : Y.Opens) (_ : y ∈ U) (P : Type u) (_ : Finite P) (x : 𝔸(P; U) ⟶ X),
    Nat.card P = e ∧ IsPullback x (𝔸(P; U) ↘ U) a U.ι

/-- The morphism `a` is, locally on its target, the projection of an affine space with `e`
coordinates. -/
def IsAffineBundle (a : X ⟶ Y) (e : ℕ) : Prop := ∀ y, IsAffineBundleAt a e y

/-- The base change of a morphism that is a bundle of affine spaces near a point is one near every
point above it. -/
theorem IsAffineBundleAt.of_isPullback {g' : X' ⟶ X} {a' : X' ⟶ Y'} {g : Y' ⟶ Y}
    (sq : IsPullback g' a' a g) {y : Y'} (h : IsAffineBundleAt a e (g y)) :
    IsAffineBundleAt a' e y := by
  obtain ⟨U, hU, P, _, x, hP, hx⟩ := h
  have h := (AffineSpace.isPullback_map (n := P) (g ∣_ U)).paste_horiz hx
  rw [morphismRestrict_ι] at h
  exact ⟨g ⁻¹ᵁ U, hU, P, ‹_›, _, hP, h.of_right' sq⟩

/-- A base change of a bundle of affine spaces is a bundle of affine spaces. -/
theorem IsAffineBundle.of_isPullback (ha : IsAffineBundle a e) {g' : X' ⟶ X} {a' : X' ⟶ Y'}
    {g : Y' ⟶ Y} (sq : IsPullback g' a' a g) : IsAffineBundle a' e :=
  fun y => .of_isPullback sq (ha (g y))

end ComparisonTheorems.GeometricCanonicalBasis
