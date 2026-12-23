/-
Plane motions and local moves of foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Basic
import Canon.Lemmas.PlanarDomain.Diffeo.Basic

/-!
# Plane motions and local moves

A foam may be seen through a motion of the plane, and it may be changed in a small turned box in
which all its seams are graphs over the height of the box.

## Main definitions

* `FoamCat.SpaceFoam.comp`: a foam seen through a homeomorphism of the plane.
* `FoamCat.SpaceFoam.IsPlaneMotion`: the motions of the plane inside the square.
* `FoamCat.SpaceFoam.IsGeneric`: all seams and dots are in general position in the plane.
* `FoamCat.SpaceFoam.IsBraidedOn`: the seams are a braid in a turned box.
* `FoamCat.SpaceFoam.IsLocalMove`: two foams which differ in such a box.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type}

/-- The foam `F` seen through the homeomorphism `φ` of the plane. -/
def comp (F : SpaceFoam ι) (φ : ℂ ≃ₜ ℂ) : SpaceFoam ι where
  gap k z := F.gap k (φ z)
  dot i := φ.symm (F.dot i)

/-- An orientation-preserving diffeomorphism of the plane which moves nothing outside a compact part
of the open square `|re| < 1`, `|im| < 1`. -/
structure IsPlaneMotion (φ : ℂ ≃ₜ ℂ) : Prop where
  /-- It is a diffeomorphism. -/
  isOrientedDiffeo : PlaneDiffeo.IsOrientedDiffeo φ
  /-- It moves nothing near the boundary of the square and outside. -/
  exists_fixed : ∃ r < 1, ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → φ z = z

/-- In the plane all seams cross each other transversally, whether they touch or not, no three of
them meet in a point, and the dots lie on no seam and are different. -/
structure IsGeneric (F : SpaceFoam ι) : Prop where
  vertex : ∀ k l z, k < l → F.gap k z = 0 → F.gap l z = 0 →
    dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z
  corner : ∀ k l m z, k < l → l < m → F.gap k z = 0 → F.gap l z = 0 → F.gap m z ≠ 0
  gap_dot : ∀ i k, F.gap k (F.dot i) ≠ 0
  dot_injective : Function.Injective F.dot

/-- The closed box about `p` of width `2 a` and height `2 b`, turned by the unit vector `c`. -/
def box (p c : ℂ) (a b : ℝ) : Set ℂ :=
  {z | |((z - p) / c).re| ≤ a ∧ |((z - p) / c).im| ≤ b}

variable (κ : ι → ℕ × ℕ × ℕ)

/-- In the box about `p` the seams of the foam `F` are a braid of strands of the colours `A`, one of
each colour at most, which do not leave the box through its sides. -/
structure IsBraidedOn (F : SpaceFoam ι) (A : Finset ℕ) (p c : ℂ) (a b : ℝ) : Prop where
  /-- The seams are graphs over the height. -/
  seam : ∀ k ∈ A, ∀ z ∈ box p c a b, fderiv ℝ (F.gap k) z c ≠ 0
  /-- They do not meet the sides. -/
  side : ∀ k ∈ A, ∀ z ∈ box p c a b, |((z - p) / c).re| = a → F.gap k z ≠ 0
  /-- There are no other seams. -/
  free : ∀ k ∉ A, ∀ z ∈ box p c a b, F.gap k z ≠ 0
  /-- Two seams which may touch cross each other in one direction only. -/
  touch : ∀ k ∈ A, ∀ l ∈ A, k < l → (∃ m ∉ A, k < m ∧ m < l ∧ 0 < F.gap m p) ∨
    ∀ z ∈ box p c a b, dx (F.gap k) z * dt (F.gap l) z ≠ dt (F.gap k) z * dx (F.gap l) z
  /-- No three seams touch. -/
  corner : ∀ k ∈ A, ∀ l ∈ A, ∀ m ∈ A, k < l → l < m → ∃ i ∉ A, k < i ∧ i < m ∧ 0 < F.gap i p
  /-- No seam bounds the facet of a dot in the box. -/
  dot : ∀ i, F.dot i ∈ box p c a b → ∀ k ∈ A, k < (κ i).1 ∨ (κ i).1 + (κ i).2.1 < k

/-- The foams `F` and `F'` differ only inside a turned box in which both are braids. -/
def IsLocalMove (F F' : SpaceFoam ι) : Prop :=
  ∃ (A : Finset ℕ) (p c : ℂ) (a b r : ℝ) (K : Set ℂ), ‖c‖ = 1 ∧ 0 < a ∧ 0 < b ∧ 0 < r ∧
    a ^ 2 + b ^ 2 < r ^ 2 ∧ (∀ z ∈ Metric.closedBall p r, |z.re| < 1 ∧ |z.im| < 1) ∧
    IsBraidedOn κ F A p c a b ∧ IsBraidedOn κ F' A p c a b ∧ IsCompact K ∧
    K ⊆ interior (box p c a b) ∧
    (∀ k, ∀ z ∉ K, F'.gap k z = F.gap k z) ∧ ∀ i, F'.dot i = F.dot i ∨ F.dot i ∈ K ∧ F'.dot i ∈ K

end FoamCat.SpaceFoam
