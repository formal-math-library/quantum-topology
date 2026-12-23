/-
Orientability of the model surfaces that occur as non-integral surfaces.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.TopManifold.ROrientation

/-!
# Orientations of the two-sphere and the two-torus

Surfaces in a three-manifold are subspaces, so an orientation of one is a `ℤ`-orientation in
local homology (`TopManifold.ROrientation`).  The two-sphere and the two-torus have one, and a
space homeomorphic to a regular space with an orientation has one.

## Main results

* `InstantonFloer.nonempty_rOrientation_of_homeomorph`
* `InstantonFloer.nonempty_rOrientation_sphere`
* `InstantonFloer.nonempty_rOrientation_torus`
-/

open TopManifold
open scoped Manifold

noncomputable section

namespace InstantonFloer

/-- Orientability passes along a homeomorphism. -/
theorem nonempty_rOrientation_of_homeomorph {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] [T1Space T] [RegularSpace T] {n : ℕ} (h : S ≃ₜ T)
    (hT : Nonempty (ROrientation ℤ n T)) : Nonempty (ROrientation ℤ n S) :=
  hT.elim fun ν => (ROrientation.exists_map_eq h h.isOpenEmbedding ν).nonempty

/-- The two-sphere is orientable. -/
theorem nonempty_rOrientation_sphere :
    Nonempty (ROrientation ℤ 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).1 (Manifold.isOrientable_sphere 2)
  rwa [finrank_euclideanSpace_fin] at h

/-- The two-torus is orientable. -/
theorem nonempty_rOrientation_torus :
    Nonempty (ROrientation ℤ 2 (Fin 2 → AddCircle (1 : ℝ))) := by
  have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 2)
    (M := Manifold.FlatTorus 2)).1 ⟨Manifold.FlatTorus.orientation 2⟩
  rwa [finrank_euclideanSpace_fin] at h

end InstantonFloer
