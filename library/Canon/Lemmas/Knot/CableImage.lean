/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Cable
import Canon.Lemmas.Knot.SphereCable

/-!
# Cables as images of torus knots

A cable of a knot `K` is the image of a torus knot under an embedding of the standard solid torus
onto a neighbourhood of `K` that carries the longitude to the longitude.

## Main results

* `Knot.isCable_iff_exists_torusKnot`
-/

open scoped Manifold
open Metric

namespace Knot

/-- **The `(p, q)`-cables of a knot `K`** are the images of the torus knot `T(p, q)` under the maps
`f` from the standard solid torus of the 3-sphere onto tubes of `K` that preserve the longitudes and
the orientation, up to isotopy. -/
theorem isCable_iff_exists_torusKnot {p q : ℤ} (h : Int.gcd p q = 1)
    {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsCable p q K C ↔ ∃ T : Tube K, T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∀ x, f (SphereTube.tube 0 0 x) = T 0 x) ∧
        ∃ C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          (∀ t, C' 0 t = f (torusKnot p q h 0 t)) ∧ C.IsotopicB C' := by
  refine exists_congr fun T => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨C', hC, hi⟩
    have hf : Function.FactorsThrough (T 0) (SphereTube.tube 0 0) := fun x y hxy => by
      obtain ⟨-, hw, k, hk⟩ := (SphereTube.tube 0).injective hxy
      have hp : Function.Periodic (fun t => T 0 (t, y.2)) (2 * Real.pi) := fun t => T.periodic 0 t _
      have e : x = (y.1 + k * (2 * Real.pi), y.2) := Prod.ext (by simp [← hk]) hw
      rw [e]
      exact hp.int_mul k y.1
    refine ⟨Function.extend (SphereTube.tube 0 0) (T 0) id, hf.extend_apply _, C', fun t => ?_, hi⟩
    rw [hC, SphereTube.torusKnot_apply_eq_tube, hf.extend_apply]
  · rintro ⟨f, hf, C', hC, hi⟩
    exact ⟨C', fun t => by rw [hC, SphereTube.torusKnot_apply_eq_tube, hf], hi⟩

end Knot
