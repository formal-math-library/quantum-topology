/-
Every knot of the three-sphere has a Seifert surface.
-/
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Existence of Seifert surfaces in the three-sphere

Every knot of the three-sphere has a Seifert surface.  A rotation of the sphere moves the knot
off a point, so that it is the image of a knot of `ℝ³` under the inverse of the stereographic
projection (`Knot.Link.exists_rotate_eq_toSphere`); the knot of `ℝ³` has a Seifert surface
(`Knot.exists_isSeifertSurface`); its image in the sphere is a Seifert surface of the rotated
knot (`Knot.IsSeifertSurface.toSphere`), and the inverse rotation carries it to a Seifert surface
of the given knot (`Knot.IsSeifertSurface.image`).

Pushed into the four-ball, a Seifert surface is a slice surface
(`Knot.IsSeifertSurface.exists_isSliceSurface`), so every knot of the three-sphere has a slice
surface.

## Main statements

* `Knot.exists_isSeifertSurface_sphere`: every knot of the three-sphere has a Seifert surface.
* `Knot.exists_isSliceSurface`: every knot of the three-sphere has a slice surface.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot

variable (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **Every knot of the three-sphere has a Seifert surface**: a compact connected orientable
smooth surface in the sphere whose boundary curve is the knot. -/
theorem exists_isSeifertSurface_sphere :
    ∃ F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSeifertSurface K F := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a rotation carries the knot onto the image of a knot of `ℝ³`
  obtain ⟨k, A, hk, -⟩ := K.exists_rotate_eq_toSphere
  obtain ⟨F, hF⟩ := exists_isSeifertSurface k
  have h1 : IsSeifertSurface (K.rotate A) (stereoInv '' F) := hk ▸ hF.toSphere
  -- the inverse rotation carries the surface back
  have hcar : K.carrier = Manifold.sphereDiffeomorph (n := 3) A.symm '' (K.rotate A).carrier := by
    conv_lhs => rw [← K.rotate_rotate_symm A]
    exact Link.carrier_rotate _ _
  exact ⟨_, h1.image (Manifold.sphereDiffeomorph (n := 3) A.symm) (by simp) hcar⟩

/-- **Every knot of the three-sphere has a slice surface**: a Seifert surface of the knot, pushed
into the four-ball. -/
theorem exists_isSliceSurface : ∃ S g, IsSliceSurface K S g := by
  obtain ⟨F, hF⟩ := exists_isSeifertSurface_sphere K
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨S, hS⟩ := hF.exists_isSliceSurface hg
  exact ⟨S, g, hS⟩

end Knot
