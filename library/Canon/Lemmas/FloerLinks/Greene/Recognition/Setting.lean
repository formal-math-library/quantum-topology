/-
Knots on the surface of a splitting: the facts from which the lens space surgery is recognised.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Knots on the surface of a splitting of genus two

A knot `k` on the common surface of a splitting `(H₁, H₂)` of the sphere has tubes that meet the
two handlebodies in the two half planes (`FloerLinks.Greene.IsSurfaceTube`).  The surgery along
the parallel of such a tube is the union of the two handlebodies, each with a two-handle attached
along `k`.

## Main definitions

* `FloerLinks.Greene.HasWinding`: the winding number of a closed curve on the circle, by lifts.
* `FloerLinks.Greene.HasLinking`: the linking number with a knot, read by maps of the
  complement to the circle.
* `FloerLinks.Greene.IsSurfaceKnot`: the facts a family of doubly primitive knots supplies.
-/

open Metric Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

/-- The closed curve `f` of length `2π` on the circle winds `d` times. -/
def HasWinding (f : ℝ → Circle) (d : ℤ) : Prop :=
  ∃ l : ℝ → ℝ, Continuous l ∧ (∀ t, Circle.exp (l t) = f t) ∧ l (2 * π) = l 0 + d * (2 * π)

/-- The closed curve `γ` off the knot `k` links it `d` times: every map of the complement to the
circle that winds once on the meridian of a positive tube winds `d` times on `γ`. -/
def HasLinking (k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (d : ℤ) : Prop :=
  ∀ (U : Knot.Tube k), U.PreservesOrientation (Manifold.sphereOrientation 3) →
    ∀ Θ : C(k.complement, Circle),
    (∀ μ : ℝ → k.complement, (∀ t, (μ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        U 0 (0, Complex.exp ((t : ℂ) * Complex.I))) → HasWinding (fun t => Θ (μ t)) 1) →
      ∀ γ' : ℝ → k.complement, (∀ t, (γ' t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = γ t) →
        HasWinding (fun t => Θ (γ' t)) d

/-- The facts about a knot `k` on the surface of a splitting of genus two which make its surface
slope surgery `L(p, _)` with dual class `± w⁻¹`: it is primitive on both sides, the surface off
`k` carries both fundamental groups, the push-off links it `± p` times, and some loop `δ` of `H₁`
off `k`, which with `k` gives a basis of the first homology of `H₁`, links it `w` times. -/
structure IsSurfaceKnot (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p : ℕ) (w : ℤ) : Prop where
  /-- The splitting. -/
  splitting : Manifold3.IsSmoothHeegaardSplitting 2 H₁ H₂
  /-- The knot is on the surface. -/
  mem_frontier : ∀ t, k 0 t ∈ frontier H₁
  /-- It is primitive in the first handlebody. -/
  primitive_fst : Manifold3.IsPrimitiveCurve H₁ k
  /-- It is primitive in the second handlebody. -/
  primitive_snd : Manifold3.IsPrimitiveCurve H₂ k
  /-- The surface off the knot carries the group of the first handlebody. -/
  surjective_fst : ∃ (hsub : frontier H₁ \ k.carrier ⊆ H₁) (x : ↥(frontier H₁ \ k.carrier)),
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H₁ \ k.carrier), H₁)) x)
  /-- The surface off the knot carries the group of the second handlebody. -/
  surjective_snd : ∃ (hsub : frontier H₂ \ k.carrier ⊆ H₂) (x : ↥(frontier H₂ \ k.carrier)),
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H₂ \ k.carrier), H₂)) x)
  /-- The push-off into the first handlebody links the knot `± p` times. -/
  framing : ∀ U : Knot.Tube k, U.PreservesOrientation (Manifold.sphereOrientation 3) →
    IsSurfaceTube H₁ H₂ U →
    ∃ m : ℤ, m.natAbs = p ∧ HasLinking k (fun t => U 0 (t, -Complex.I)) m
  /-- The loop `δ`. -/
  core : ∃ δ : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), δ (2 * π) = δ 0 ∧
    (∀ t, δ t ∈ H₁ ∧ δ t ∉ k.carrier) ∧
    (∃ (φ₁ φ₂ : C(H₁, Circle)) (a b c d : ℤ), (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      (∀ κ : ℝ → H₁, (∀ t, (κ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = k 0 t) →
        HasWinding (fun t => φ₁ (κ t)) a ∧ HasWinding (fun t => φ₂ (κ t)) c) ∧
      ∀ δ' : ℝ → H₁, (∀ t, (δ' t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = δ t) →
        HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
    HasLinking k δ w

end FloerLinks.Greene

end
