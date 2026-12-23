import Canon.Bridge.Proofs.CGP.State.Reflect.Surface
import Canon.Lemmas.Links2.Proofs.DecoratedSurface.Surface
import Canon.Published2.DecoratedSurface.Opposite

/-!
# The opposite of a decorated surface

The proofs reflect a decorated surface with numbered marked points; the official opposite is that
of a surface with a set of marked points.  The two differ in the tangent vectors of the marked
points: the reflection reverses them, and the official opposite keeps them.  So forgetting the
numbers does not take the first to the second as soon as there is a marked point.

## Main results

* `range_markOf_reflect`: the marked points of the reflection are the marked points with the
  opposite signs and the opposite tangent vectors.
* `classOf_reflect`: the class of the reflection is the class of the surface.
-/

open AlgebraicTopology SharedLemmasB.DecoratedSurface BordismB CGP Set

noncomputable section

namespace Published2.Links.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (T : Canon.DecoratedSurface r)

/-- The degree of a marked point does not change under the reflection: its meridian is run in the
other direction, and its sign is the opposite one. -/
theorem pointDegree_reflect (i : Fin T.numPoints) :
    pointDegree T.reflect i = pointDegree T i := by
  obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := T.surface.reverse)
    (finite_range fun i => (T.point i).proj) (mem_range_self i)
  have h₁ := pointDegree_eq T.reflect i hγ
  have h₂ := pointDegree_eq T i (Canon.DecoratedSurface.isPointMeridian_reverse hγ)
  rw [Canon.loopHomologyClass_inv, map_neg] at h₂
  rw [h₁, h₂]
  cases hs : T.sign i <;> simp [hs]

/-- The marked point `p` on the reflected surface: the sign and the tangent vector are reversed. The
official `Published2.DecoratedSurface.oppositePoint` reverses the sign only. -/
def reflectPoint {S : ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    MarkedPoint r S.reverse where
  pt := p.pt
  positive := !p.positive
  vec := -p.vec
  vec_ne_zero h := p.vec_ne_zero (neg_eq_zero.1 h)
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

/-- The marked points of the reflection are the marked points with the opposite signs and the
opposite tangent vectors. -/
theorem markOf_reflect (i : Fin T.numPoints) :
    markOf T.reflect i = reflectPoint (markOf T i) := by
  refine markedPoint_eq rfl ?_ rfl (pointDegree_reflect T i)
  show (if (!T.sign i) = true then -(T.point i).2 else (T.point i).2) =
    -(if T.sign i then -(T.point i).2 else (T.point i).2)
  cases T.sign i <;> simp

/-- The marked points of the reflection, as a set. -/
theorem range_markOf_reflect :
    range (markOf T.reflect) = reflectPoint '' range (markOf T) := by
  rw [← range_comp]
  exact congrArg range (funext (markOf_reflect T))

/-- The complement of the marked points does not change under the reflection. -/
def reflectCompl : C(↥(MarkedPoint.pt '' range (markOf T.reflect))ᶜ,
    ↥(MarkedPoint.pt '' range (markOf T))ᶜ) :=
  .inclusion (compl_subset_compl.2
    ((pt_image_range_markOf T).trans (pt_image_range_markOf T.reflect).symm).subset)

/-- The class of the reflection is the class of the surface. -/
theorem classOf_reflect : classOf T.reflect =
    Canon.RelativeCohomologyOne.map (reflectCompl T) (fun _ h => h) (classOf T) := by
  rw [classOf, classOf, map_neg]
  exact congrArg Neg.neg (Canon.RelativeCohomologyOne.map_map (reflectCompl T) (fun _ h => h)
    (complOf T) (mapsTo_complOf T) T.omega).symm

end Published2.Links.DecoratedSurface
