/-
Lemmas only: compact cuts of space by two functions and their families.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Sutured.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Knot.SphereThree

/-!
# Cuts of space by two functions

A height and a sign cut space when the height is positive off a compact set, its zeros are regular
and the zeros of the sign cut them transversely.  Along a family of cuts the sutured piece left
outside is carried by diffeomorphisms of the sphere.  A cut is generic when along the suture
neither gradient lies on an axis and the two are orthogonal, which is what sampling it on lattices
asks.

## Main definitions

* `FloerLinks.Detection.IsCutFamily`, `FloerLinks.Detection.IsGenericCut`
* `FloerLinks.Detection.IsCarried`
-/

open Set Function Canon.Sutured
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- Smooth families of heights and signs that cut space at all times of the unit interval: the
heights are positive off a compact set, their zeros regular and those of the signs transversal. -/
structure IsCutFamily (H S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The heights are smooth. -/
  contDiff_height : ContDiff ℝ ∞ (uncurry H)
  /-- The signs are smooth. -/
  contDiff_sign : ContDiff ℝ ∞ (uncurry S)
  /-- Off a compact set the heights are positive. -/
  exists_compact : ∃ C, IsCompact C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ C, 0 < H t x
  /-- The edges are regular. -/
  regular : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → fderiv ℝ (H t) x ≠ 0
  /-- The sutures are cut out transversely. -/
  transverse : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
    Surjective (fderiv ℝ (fun y => (H t y, S t y)) x)

/-- A cut in general position with the axes: at the suture each of the two differentials is not
zero on two axes, and the gradients are orthogonal. -/
structure IsGenericCut (f s : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ f
  /-- The sign is smooth. -/
  contDiff_sign : ContDiff ℝ ∞ s
  /-- Off a compact set the height is positive. -/
  exists_compact : ∃ C, IsCompact C ∧ ∀ x ∉ C, 0 < f x
  /-- The edge is regular. -/
  regular : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0
  /-- At the suture the height varies along two axes. -/
  height_axes : ∀ x, f x = 0 → s x = 0 →
    ∀ p, ∃ q, q ≠ p ∧ fderiv ℝ f x (EuclideanSpace.single q 1) ≠ 0
  /-- At the suture the sign varies along two axes. -/
  sign_axes : ∀ x, f x = 0 → s x = 0 →
    ∀ p, ∃ q, q ≠ p ∧ fderiv ℝ s x (EuclideanSpace.single q 1) ≠ 0
  /-- At the suture the gradients are orthogonal. -/
  orthogonal : ∀ x, f x = 0 → s x = 0 →
    ∑ q, fderiv ℝ f x (EuclideanSpace.single q 1) * fderiv ℝ s x (EuclideanSpace.single q 1) = 0

/-- Through the diffeomorphism the piece is what the cut leaves outside, with its signs on the
edge. -/
structure IsCarried (P : Piece SphereThree) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (f s : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The height has the signs of the cut. -/
  height : ∀ x, (0 < P.height (e (toSphereThree x)) ↔ 0 < f x) ∧
    (P.height (e (toSphereThree x)) = 0 ↔ f x = 0)
  /-- The point at infinity is inside the piece. -/
  pole : 0 < P.height (e SphereThree.northPole)
  /-- On the edge the signs agree. -/
  sign : ∀ x, f x = 0 → (0 < P.sign (e (toSphereThree x)) ↔ 0 < s x) ∧
    (P.sign (e (toSphereThree x)) = 0 ↔ s x = 0)

end FloerLinks.Detection
