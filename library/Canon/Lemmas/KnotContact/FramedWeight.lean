/-
Weights of punctured discs by frames over them.
-/
import Canon.Lemmas.KnotContact.DiscWeight.Coordinates

/-!
# Weights by frames

The covectors of a punctured disc on the cone over the unit conormal lift of a knot give a map to
the sphere, and the unit tangent of the knot gives a field of tangent vectors of the sphere along
the boundary.  The winding of this field in a frame over the disc determines the exponent of the
fibre sphere in the weight of the disc, when the boundary is closed up by endpoint paths with a
null homotopy of frames along them.

## Main definitions

* `KnotContact.FramedPath K N c`: endpoint paths of a chord with a null homotopy of frames.
* `KnotContact.ConeDisc.HasFramedWeight`: the exponents of `λ`, `μ` and `U` by frames.
-/

open scoped RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The endpoint paths of a chord and a null homotopy of frames of `ℝ³` whose first vector is the
covector along the path from the end to the beginning of the chord, with the angle of the tangent of
the knot along this path in the frame. -/
structure FramedPath (K : SpaceKnot) (N : ℝ → Space) (c : ReebChord K) extends
    CappingCoord K N c where
  /-- The angle of the tangent of the knot along the path, in the frame. -/
  angle : ℝ → ℝ
  /-- The angle is continuous. -/
  continuousOn_angle : ContinuousOn angle (Set.Icc 0 1)
  /-- The homotopy of pairs of orthonormal vectors. -/
  frame : ℝ × ℝ → Space × Space
  /-- It is continuous. -/
  continuousOn_frame : ContinuousOn frame (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  /-- It consists of pairs of orthonormal vectors. -/
  orthonormal : ∀ a ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
    ‖(frame a).1‖ = 1 ∧ ‖(frame a).2‖ = 1 ∧ ⟪(frame a).1, (frame a).2⟫ = 0
  /-- On the bottom edge the first vector is the covector along the path and the tangent of the
  knot has the given angle. -/
  bottom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    let a := (1 - t) • finishCoord + t • startCoord
    (frame (t, 0)).1 = (torusPoint K N a.1 a.2).2 ∧
      unitTangent K a.1 = Real.cos (angle t) • (frame (t, 0)).2 +
        Real.sin (angle t) • cross (frame (t, 0)).1 (frame (t, 0)).2
  /-- On the other three edges it is constant. -/
  edges : ∀ r ∈ Set.Icc (0 : ℝ) 1,
    frame (0, r) = frame (0, 0) ∧ frame (1, r) = frame (0, 0) ∧ frame (r, 1) = frame (0, 0)

/-- What a framed path adds to the three angles on passing the chord from its end to its beginning:
in the parameter of the knot, in the meridian angle and in the angle of the tangent. -/
def FramedPath.jump {c : ReebChord K} (γ : FramedPath K N c) : Fin 3 → ℝ :=
  ![γ.startCoord.1 - γ.finishCoord.1, γ.startCoord.2 - γ.finishCoord.2, γ.angle 1 - γ.angle 0]

/-- Three angles by which the closed-up boundary of a disc turns, along the knot, about it and
of its tangent in a frame, give the exponents `m 0`, `m 1` and `m 2`. -/
def HasExponents (total : Fin 3 → ℝ) (m : Fin 3 → ℤ) : Prop :=
  total 0 = 2 * Real.pi * m 0 ∧ total 1 = 2 * Real.pi * m 1 ∧
    total 2 + total 0 + total 1 = -(4 * Real.pi * m 2)

/-- The field `e` is a unit field orthogonal to the covectors of `u` over the half plane without
the points `x`, continuous up to the boundary and at infinity. -/
def IsFrame {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (e : ℂ → Space) : Prop :=
  ContinuousOn e upperHalf ∧
    (∃ e₀, Filter.Tendsto e (Filter.cocompact ℂ ⊓ Filter.principal upperHalf) (𝓝 e₀)) ∧
    ∀ z ∈ puncturedHalf x, ‖e z‖ = 1 ∧ ⟪e z, direction (u z)⟫ = 0

/-- Continuous angles along the boundary of `u`: the two coordinates on the lift and the angle of
the tangent of the knot in the frame `e`. -/
def IsBoundaryLift (K : SpaceKnot) (N : ℝ → Space) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)
    (e : ℂ → Space) (lift : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ s : ℝ, (∀ i, s ≠ x i) →
    let p := direction (u s)
    ContinuousAt lift s ∧ torusPoint K N (lift s 0) (lift s 1) = ((u s).1, p) ∧
      unitTangent K (lift s 0) =
        Real.cos (lift s 2) • e s + Real.sin (lift s 2) • cross p (e s)

/-- The disc has the exponents `m 0`, `m 1` and `m 2` of `λ`, `μ` and `U` for the framed paths: its
boundary, closed up by the paths, winds `m 0` times along the knot and `m 1` times about it, and if
`r` is the winding of the tangent of the knot in a frame over the disc then
`r + m 0 + m 1 = -2 m 2`. -/
def ConeDisc.HasFramedWeight {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)
    (hN : IsSeifertNormal K N) (path : ∀ c, FramedPath K N c) (m : Fin 3 → ℤ) : Prop :=
  (∃ A, D.HasArcTurns hN (fun c => (path c).toCappingCoord) A ∧
    ∀ l, m (Fin.castSucc l) = ∑ j, A j l) ∧
  ∃ (e : ℂ → Space) (lift : ℝ → Fin 3 → ℝ) (top bot : Fin 3 → ℝ)
      (left right : Fin D.arity → Fin 3 → ℝ),
    IsFrame D.puncture D.toFun e ∧ IsBoundaryLift K N D.puncture D.toFun e lift ∧
    Filter.Tendsto lift Filter.atTop (𝓝 top) ∧ Filter.Tendsto lift Filter.atBot (𝓝 bot) ∧
    (∀ i, Filter.Tendsto lift (𝓝[<] D.puncture i) (𝓝 (left i)) ∧
      Filter.Tendsto lift (𝓝[>] D.puncture i) (𝓝 (right i))) ∧
    HasExponents (fun j => top j - bot j - (path D.positive).jump j -
      ∑ i, (right i j - left i j - (path (D.negative i)).jump j)) m

end KnotContact

end
