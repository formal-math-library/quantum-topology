/-
A global Lagrangian frame off the zero section that is tangent to the cone over a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# A global frame for the boundary condition

The tangent spaces of the cone over a knot and a point extend to a field of Lagrangian subspaces of
`dp ∧ dq` on the whole cotangent bundle off the zero section, with an explicit frame.  A Lagrangian
subspace is totally real for every tamed almost complex structure, so the frame is also a complex
one, and in it the boundary condition of the linearised equation of every disc is `ℝ³`.

## Main definitions

* `KnotContact.shearFrame`: the frames.
* `KnotContact.LinkField K p`: vector fields of space that extend the velocity and the acceleration
  of the knot; `KnotContact.LinkField.frame`: the global frame that they give.
* `KnotContact.LinkField.target`: the framed target of an almost complex structure.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The vector of three-space with given coordinates. -/
def toSpace : (Fin 3 → ℝ) →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

/-- The frame `e ↦ (⟪t, e⟫ t, a e - ⟪t, e⟫ z)`.  Its image is Lagrangian for `dp ∧ dq`, for all
vectors `t` and `z`. -/
def shearFrame (a : ℝ) (t z : Space) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  (((innerSL ℝ t).smulRight t).prod
    (a • ContinuousLinearMap.id ℝ Space - (innerSL ℝ t).smulRight z)).comp toSpace

/-- Vector fields of space that extend the unit tangent vector of the knot and its acceleration, the
first one zero at the point. -/
structure LinkField (K : SpaceKnot) (p : Space) where
  /-- The first field. -/
  tangent : Space → Space
  /-- The second field. -/
  bend : Space → Space
  /-- The first field is smooth. -/
  contDiff_tangent : ContDiff ℝ ∞ tangent
  /-- The second field is smooth. -/
  contDiff_bend : ContDiff ℝ ∞ bend
  /-- The first field has compact support. -/
  hasCompactSupport_tangent : HasCompactSupport tangent
  /-- The second field has compact support. -/
  hasCompactSupport_bend : HasCompactSupport bend
  /-- The first field is the unit tangent vector along the knot. -/
  tangent_knot : ∀ s, tangent (K 0 s) = ‖deriv (K 0) s‖⁻¹ • deriv (K 0) s
  /-- The second field is the acceleration over the square of the speed. -/
  bend_knot : ∀ s, bend (K 0 s) = (‖deriv (K 0) s‖ ^ 2)⁻¹ • deriv (deriv (K 0)) s
  /-- The first field is zero at the point. -/
  tangent_point : tangent p = 0

/-- The frame over the complex numbers that a real frame gives for an almost complex structure. -/
def complexify (J : Phase → Phase →L[ℝ] Phase) (N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) (x : Phase) :
    Vec →L[ℝ] Phase :=
  (N x).comp (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)) +
    (J x).comp ((N x).comp
      (ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)))

namespace LinkField

variable {K : SpaceKnot} {p : Space} (V : LinkField K p)

/-- The first field, made normal to the covector. -/
def direction (x : Phase) : Space :=
  V.tangent x.1 - (⟪x.2, V.tangent x.1⟫ / ‖x.2‖ ^ 2) • x.2

/-- The global frame.  On the cones over the knot and the point it is tangent to them. -/
def frame (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  shearFrame ‖x.2‖ (V.direction x) ((‖x.2‖ + ⟪x.2, V.bend x.1⟫) • V.direction x)

/-- The framed target for an almost complex structure. -/
def target (J : Phase → Phase →L[ℝ] Phase) : FramedTarget where
  acs := J
  frame := complexify J V.frame
  boundary := V.frame

end LinkField

end KnotContact

end
