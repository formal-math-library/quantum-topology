/-
Finite complexes mapped into a subset of a vector space by expanding maps of class `C¹`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Patches

A patch of a subset `M` of a normed space is a finite simplicial complex with a map of class `C¹`
that sends its polyhedron into `M` and expands distances there up to a factor.  A patch that covers
a manifold is a triangulation of it of class `C¹`.

## Main definitions

* `FurtherTheory.SmoothTriangulation.IsPatch`
-/

open Set Geometry

namespace FurtherTheory.SmoothTriangulation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite complex with a map of class `C¹` that sends its polyhedron into `M` and is expanding
there. -/
structure IsPatch (M : Set F) {q : ℕ} (K : SimplicialComplex ℝ (Fin q → ℝ))
    (h : (Fin q → ℝ) → F) : Prop where
  finite : K.faces.Finite
  contDiff : ContDiff ℝ 1 h
  mapsTo : MapsTo h K.space M
  expanding : ∃ c > 0, ∀ x ∈ K.space, ∀ y ∈ K.space, c * ‖x - y‖ ≤ ‖h x - h y‖

end FurtherTheory.SmoothTriangulation
