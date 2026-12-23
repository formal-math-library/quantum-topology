/-
Two tubes in a manifold, cut open and joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Joins

Let `X` contain two disjoint tubes, products of a closed manifold `S` and the plane.  In each plane
cut out a segment, and join the two planes crosswise along the segments.  The result is a double
covering of the plane branched over the ends of the segment: the punctured plane with the map
`u ↦ (u - u⁻¹) / 2`.  So the join of `X` is the complement of the segments, times `S`, together with
the product of `S` and the punctured plane.

If `X` is the cylinder over `Y` and the tubes come from collars of two copies of `S` in `Y`, the
slice of the join at time zero is `Y` cut along both copies and glued again crosswise.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.fold`: the double covering.
* `FurtherProofs.InstantonKnot.Join.IsTubePair`: two disjoint tubes.
* `FurtherProofs.InstantonKnot.Join.IsJoin Φ i r`: the join of the tubes `Φ`.
* `FurtherProofs.InstantonKnot.Join.collarTube u`: the tubes in the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- A double covering of the plane by the punctured plane, branched over `I` and `-I`. -/
def fold (u : ℂ) : ℂ := (u - u⁻¹) / 2

/-- The segment between the branch points. -/
def slit : Set ℂ := {z | z.re = 0 ∧ |z.im| ≤ 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {S X Y Z : Type*} [TopologicalSpace S] [ChartedSpace H' S] [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H Z]

/-- Disjoint tubes about two copies of `S`: products of `S` and the plane. -/
structure IsTubePair (Φ : (S ⊕ S) × ℂ → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding Φ
  isLocalDiffeomorph_inl :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I ∞ fun p : S × ℂ => Φ (.inl p.1, p.2)
  isLocalDiffeomorph_inr :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℂ)) I ∞ fun p : S × ℂ => Φ (.inr p.1, p.2)

/-- The part of the tubes that is cut out. -/
def slits (Φ : (S ⊕ S) × ℂ → X) : Set X := Φ '' {p | p.2 ∈ slit}

/-- The manifold `Z` is the join of `X` along the tubes `Φ`: it consists of the complement of the
slits, by the map `i`, and of the product of `S` and the punctured plane, by the map `r`. -/
structure IsJoin (Φ : (S ⊕ S) × ℂ → X) (i : X → Z) (r : S × ℂ → Z) : Prop where
  isLocalDiffeomorphAt_left : ∀ x ∉ slits Φ, IsLocalDiffeomorphAt I I ∞ i x
  injOn_left : InjOn i (slits Φ)ᶜ
  isLocalDiffeomorphAt_right :
    ∀ p : S × ℂ, p.2 ≠ 0 → IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) I ∞ r p
  injOn_right : InjOn r {p | p.2 ≠ 0}
  /-- Outside the unit circle the second part lies in the first tube. -/
  apply_eq_inl : ∀ s u, 1 < ‖u‖ → r (s, u) = i (Φ (.inl s, fold u))
  /-- Inside the unit circle it lies in the second tube. -/
  apply_eq_inr : ∀ s u, u ≠ 0 → ‖u‖ < 1 → r (s, u) = i (Φ (.inr s, fold u))
  notMem : ∀ s u, ‖u‖ = 1 → r (s, u) ∉ i '' (slits Φ)ᶜ
  cover : ∀ z, z ∈ i '' (slits Φ)ᶜ ∨ ∃ s u, ‖u‖ = 1 ∧ r (s, u) = z

/-- The tube in the cylinder over `Y` that a collar gives. -/
def collarTube (u : S × ℝ → Y) (p : S × ℂ) : ℝ × Y := (p.2.im, u (p.1, p.2.re))

end FurtherProofs.InstantonKnot.Join
