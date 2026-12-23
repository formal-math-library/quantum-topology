/-
The topological type of a two-sided spanning surface of a knot.
-/
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Knot.SpanExistence

/-!
# The type of a two-sided spanning surface

A two-sided spanning surface of a knot of `ℝ³` (`Knot.IsOrientedSpan`) is a compact orientable
surface of some genus `g` with one boundary circle, and the group of its classes of maps to the
circle is free of rank `2 g`: the surface is the carrier of a bordism from the empty manifold to
the circle (`Knot.IsOrientedSpan.exists_bordism`), and a connected bordism of that kind has a
type and the rank `2 g` (`BordismB.exists_isOfType_of_homeomorph`).

## Main statements

* `Knot.IsOrientedSpan.exists_isOfType`: the type and the rank.
* `Knot.IsOrientedSpan.isSeifertSurface`: a two-sided spanning surface is a Seifert surface.
* `Knot.exists_isSeifertSurface`: every knot of `ℝ³` has a Seifert surface.
* `Knot.IsOrientedSpan.two_mul_genus_le`: twice the genus of the knot is at most the rank of
  every two-sided spanning surface.
-/

open scoped Manifold ContDiff
open Set Module

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A two-sided spanning surface of a knot of `ℝ³` is a surface of some genus `g` with one
boundary circle and no puncture, and the group of its classes of maps to the circle is finitely
generated of rank `2 g`. -/
theorem IsOrientedSpan.exists_isOfType (h : IsOrientedSpan K F ν) :
    ∃ g : ℕ, Surface.IsOfType F g 1 0 ∧ Module.Finite ℤ (Bruschlinsky.H1 F) ∧
      finrank ℤ (Bruschlinsky.H1 F) = 2 * g := by
  obtain ⟨W, ⟨e⟩⟩ := h.exists_bordism
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 h.isConnected
  exact W.exists_isOfType_of_homeomorph e

/-- A two-sided spanning surface of a knot of `ℝ³` is a Seifert surface of the knot. -/
theorem IsOrientedSpan.isSeifertSurface (h : IsOrientedSpan K F ν) : IsSeifertSurface K F := by
  obtain ⟨g, hg, -⟩ := h.exists_isOfType
  exact ⟨⟨g, hg⟩, h.isSurfaceAt, h.isSurfaceWithEdgeAt⟩

/-- Every knot of `ℝ³` has a Seifert surface. -/
theorem exists_isSeifertSurface (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)), IsSeifertSurface K F := by
  obtain ⟨F, ν, h⟩ := exists_isOrientedSpan K
  exact ⟨F, h.isSeifertSurface⟩

/-- The classes of maps to the circle of a two-sided spanning surface of a knot form a finitely
generated group. -/
theorem IsOrientedSpan.finite_H1 (h : IsOrientedSpan K F ν) :
    Module.Finite ℤ (Bruschlinsky.H1 F) := by
  obtain ⟨g, -, hf, -⟩ := h.exists_isOfType
  exact hf

/-- Twice the genus of a knot is at most the rank of the group of classes of maps to the circle
of each of its two-sided spanning surfaces. -/
theorem IsOrientedSpan.two_mul_genus_le (h : IsOrientedSpan K F ν) :
    2 * genus K ≤ finrank ℤ (Bruschlinsky.H1 F) := by
  obtain ⟨g, hg, -, hr⟩ := h.exists_isOfType
  rw [hr]
  exact Nat.mul_le_mul_left 2 (genus_le h.isSeifertSurface hg)

end Knot
