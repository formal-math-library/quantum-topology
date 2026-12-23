import Canon.Lemmas.Port.Compare.SphereOrientation

/-!
# The standard orientation of the sphere

Some proofs orient the tangent space of the unit sphere at `x` so that the map that puts the outward
normal `x` in front of a tangent frame preserves orientation. This is the official orientation of
the sphere, the ray of the volume form `det (x, v₁, …, vₙ)`.

## Main results

* `Published3.Links.SphereOrientation.orient_sphere`
-/

noncomputable section

open scoped Manifold

namespace Published3.Links.SphereOrientation

/-- **The orientation of the sphere.** At every point of the unit sphere both definitions give the
same orientation of the tangent space. -/
theorem orient_sphere (n : ℕ) (x : Port.UnitSphere n) :
    (Port.ManifoldOrientation.sphere n).orient x = (Manifold.sphereOrientation n).toFun x := by
  rw [← Manifold.toPort_sphereOrientation]
  rfl

end Published3.Links.SphereOrientation

end
