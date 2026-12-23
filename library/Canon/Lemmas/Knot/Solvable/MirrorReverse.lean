/-
Solvability of the reversed mirror image of a solvable knot.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.ClaspCurve.Basic
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold3.DehnSurgeryTube

/-!
# Mirror images and reversals of solvable knots

A diffeomorphism of the 3-sphere and the reversal of a knot do not change the zero surgery, so
they do not change solvability: the same manifold and the same solution serve for the new knot,
with the tube carried along.

## Main results

* `Knot.IsSolvable.mapDiffeo`: the image of a solvable knot under a diffeomorphism of the sphere.
* `Knot.IsSolvable.reverse`: the reverse of a solvable knot.
* `Knot.IsSolvable.mirror_reverse`: the reversed mirror image of a solvable knot.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A diffeomorphism of the 3-sphere carries a solvable knot to a solvable knot, whether or not
it preserves the orientation. -/
theorem IsSolvable.mapDiffeo (h : IsSolvable m K)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSolvable m (K.mapDiffeo Φ) := by
  obtain ⟨T, M, _, W, _, i, hT, hM, hi⟩ := h
  refine ⟨T.mapDiffeo Φ, M, _, W, _, i, (T.isZeroFramed_mapDiffeo_iff Φ).2 hT, ?_, hi⟩
  exact (Manifold3.isDehnSurgery_iff_of_homeomorph Φ.toHomeomorph
    (fun _ _ => rfl) _ _ M).2 hM

/-- The reverse of a solvable knot is solvable. -/
theorem IsSolvable.reverse (h : IsSolvable m K) : IsSolvable m K.reverse := by
  obtain ⟨T, M, _, W, _, i, hT, hM, hi⟩ := h
  exact ⟨T.rev, M, _, W, _, i, T.isZeroFramed_rev_iff.2 hT,
    (Manifold3.isDehnSurgery_iff_of_reverse (fun _ _ _ => rfl) _ _ M).2 hM, hi⟩

/-- The reversed mirror image of a solvable knot of `ℝ³`, seen in the 3-sphere, is solvable at
the same level. -/
theorem IsSolvable.mirror_reverse {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSolvable m k.toSphere) : IsSolvable m k.mirror.reverse.toSphere := by
  rw [Link.toSphere_reverse, Braid.mirror_toSphere_eq_mapDiffeo]
  exact (h.mapDiffeo Braid.reflectDiffeomorph).reverse

end Knot
