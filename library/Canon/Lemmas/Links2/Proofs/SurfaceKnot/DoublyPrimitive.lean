/-
Knots on the surface of a splitting with their slope and class, and doubly primitive knots.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting

/-!
# Surface knots and doubly primitive knots

`FloerLinks.Greene.IsSurfaceKnot` records a knot on the surface of a splitting of genus two that
is primitive in both handlebodies, together with its surface slope and the class of its dual knot.
Such a knot, and every knot isotopic to it, is doubly primitive.

## Main results

* `Published2.Links.SurfaceKnot.isDoublyPrimitive_of_unorientedEquivalent`: a knot isotopic to a
  surface knot is doubly primitive.
-/

open Metric
open scoped Manifold

namespace Published2.Links.SurfaceKnot

/-- A knot of the sphere that is isotopic, up to reversal, to a surface knot is doubly
primitive. -/
theorem isDoublyPrimitive_of_unorientedEquivalent
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℕ} {w : ℤ}
    (hK : K.UnorientedEquivalent k) (h : FloerLinks.Greene.IsSurfaceKnot H₁ H₂ k p w) :
    Knot.IsDoublyPrimitive K :=
  ⟨H₁, H₂, k, h.splitting, hK, h.primitive_fst, h.primitive_snd⟩

end Published2.Links.SurfaceKnot
