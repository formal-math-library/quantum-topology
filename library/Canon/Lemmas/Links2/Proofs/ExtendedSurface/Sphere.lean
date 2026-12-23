import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model
import Canon.Published2.ExtendedSurface.Sphere

/-!
# The extended 2-sphere in two versions

`Published2.ExtendedSurface.sphere` and `Canon.Neck.sphere` are the unit sphere of `ℝ³` with one
and the same orientation. The Lagrangian subspace is the zero subspace in the first and the whole
first cohomology in the second, and these agree, because the first cohomology vanishes.

## Main results

* `Published2.Links.ExtendedSurface.toOther_sphere`: the two extended surfaces agree.
-/

namespace Published2.Links.ExtendedSurface

/-- A surface without first cohomology is an extended surface in one way only. -/
private theorem ext_of_subsingleton {S T : Canon.ExtendedSurface} (h : S.surface = T.surface)
    (h0 : Subsingleton (Canon.RealFirstCohomology T.surface.carrier)) : S = T := by
  obtain ⟨M, L, hL⟩ := S
  obtain ⟨N, L', hL'⟩ := T
  subst h
  congr
  exact Submodule.ext fun u => by simp [Subsingleton.elim u 0]

/-- **The extended 2-spheres agree**: read in the other version of extended surfaces,
`Published2.ExtendedSurface.sphere` is `Canon.Neck.sphere`. -/
theorem toOther_sphere :
    BordismB.ExtendedSurface.toOther Published2.ExtendedSurface.sphere = Canon.Neck.sphere := by
  refine ext_of_subsingleton ?_ Canon.Neck.subsingleton_realFirstCohomology_sphere
  show (⟨_, _⟩ : Canon.ClosedOrientedManifold 2) = ⟨_, _⟩
  congr 1
  exact Manifold.toOther_sphereOrientation 2

end Published2.Links.ExtendedSurface
