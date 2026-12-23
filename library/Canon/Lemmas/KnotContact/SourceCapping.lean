/-
The capping operators of Ekholm, Etnyre, Ng and Sullivan.
-/
import Canon.KnotContact.ConormalDGA
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndProblem

/-!
# The capping operators of the source

For a structure lifted from the base the boundary planes at the two ends of a chord lie in one
complex vector space.  Ekholm, Etnyre, Ng and Sullivan join them by a rotation in two complex
directions of the contact plane and take the equation `∂ξ/∂x + i ∂ξ/∂y = 0` with this boundary
condition.  At a negative puncture one angle is positive and the other one negative, at a positive
puncture both are negative.  The operator need not be onto, so its determinant line is oriented by
unknowns and equations together.

The boundary condition of a `CappingOperator` may make one full turn more.  Solutions for the longer
path that vanish at an inner point, in the direction of the turn, are solutions for the shorter one:
the full turn splits off a complex line, and this carries its complex orientation.

## Main definitions

* `KnotContact.CappingEnds`: what the capping operators of the source at a puncture depend on.
* `KnotContact.ReebChord.cappingEnds J c`: the case of a negative puncture at a chord.
* `KnotContact.ClosingPath E`: the boundary conditions of the source.
* `KnotContact.SourceCapping E`: its oriented capping operators.
* `KnotContact.SourceCapping.completed`: the same operator with its full turn added.
* `KnotContact.SourceCapping.Corresponds S C`: the orientations of `S` and `C` are the same.
-/

open Complex (I)
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The part of a closing path that lies behind the boundary point `s`. -/
def closingTime (s : ℝ) : ℝ :=
  Real.smoothTransition ((s + 1) / 2)

/-- A function on the half plane with one zero, at `i`, that is one far out.  On the boundary it
turns once. -/
def turnFactor (z : ℂ) : ℂ :=
  1 - Real.smoothTransition (4 - ‖z‖) * (2 * I / (z + I))

/-- Multiplication by `turnFactor` in the direction `e 1` of the basis `e`. -/
def fullTurn (e : Module.Basis (Fin 3) ℂ Vec) (z : ℂ) : Vec →L[ℂ] Vec :=
  .id ℂ Vec + (turnFactor z - 1) • (e.coord 1).toContinuousLinearMap.smulRight (e 1)

/-- The problem with one full turn in the direction `e 1` added to its boundary condition.  The
value at `i` in this direction, a complex number, is added to the equations. -/
def EndProblem.withFullTurn (E : EndProblem) (e : Module.Basis (Fin 3) ℂ Vec) : EndProblem where
  frame s := ((fullTurn e s).restrictScalars ℝ).comp (E.frame s)
  potential := gaugePotential (fun z => (fullTurn e z).inverse) E.potential
  unknowns := E.unknowns
  image j z := fullTurn e z (E.image j z)
  equations := E.equations + 2
  form := Fin.append (fun i ξ => E.form i fun z => (fullTurn e z).inverse (ξ z))
    ![fun ξ => (e.coord 1 (ξ I)).re, fun ξ => (e.coord 1 (ξ I)).im]

/-- What the capping operators of the source at a puncture depend on. -/
structure CappingEnds where
  /-- The boundary plane on the left. -/
  left : (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The boundary plane on the right. -/
  right : (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The radial vector. -/
  radial : Vec
  /-- The angles of the two rotations lie between these multiples of `π` and the next ones. -/
  halfTurns : Fin 2 → ℤ
  /-- A full turn is added. -/
  hasFullTurn : Bool

/-- A negative puncture at a chord.  The planes are those at its end and at its start.  The first
angle is positive and less than `π`, the second one negative: above `-π` for even and between `-2π`
and `-π` for odd degree.  A full turn is added in positive degree. -/
def ReebChord.cappingEnds {K : SpaceKnot} (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) :
    CappingEnds where
  left := coneCondition K J c.finish
  right := coneCondition K J c.start
  radial := radialVector J c
  halfTurns := ![0, if Even c.degree then -1 else -2]
  hasFullTurn := c.degree != 0

/-- A closing path of the source: two complex directions are rotated from the one boundary plane to
the other. -/
structure ClosingPath (E : CappingEnds) where
  /-- The directions that are rotated, and the radial one. -/
  axis : Module.Basis (Fin 3) ℂ Vec
  /-- The angles. -/
  angle : Fin 3 → ℝ
  /-- The boundary condition, with its trivialisation. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  axis_two : axis 2 = E.radial
  angle_mem : ∀ i : Fin 2,
    angle i.castSucc ∈ Set.Ioo (E.halfTurns i * Real.pi) ((E.halfTurns i + 1) * Real.pi)
  angle_two : angle 2 = 0
  contDiff_frame : ContDiff ℝ ∞ frame
  frame_left : ∀ s ≤ -1, frame s = E.left
  frame_right : ∀ s ≥ 1, frame s = E.right
  range_frame : ∀ s, Set.range (frame s) =
    Submodule.span ℝ (Set.range fun i => Complex.exp (angle i * closingTime s * I) • axis i)

/-- A capping operator of the source, with an orientation of its determinant line: the equation
`∂ξ/∂x + i ∂ξ/∂y = 0` with a closing path as its boundary condition.  Unknowns and equations that
make it uniquely solvable give the orientation. -/
structure SourceCapping (E : CappingEnds) extends ClosingPath E where
  /-- The number of added unknowns. -/
  unknowns : ℕ
  /-- The images of the added unknowns. -/
  image : Fin unknowns → ℂ → Vec
  /-- The number of added equations. -/
  equations : ℕ
  /-- The added equations. -/
  form : Fin equations → (ℂ → Vec) → ℝ
  even_unknowns : Even unknowns
  isFramed : EndProblem.IsFramed ⟨frame, 0, unknowns, image, equations, form⟩ E.radial
  /-- The images of the unknowns vanish far out. -/
  image_far : ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → image j z = 0
  /-- The equations do not evaluate at `i`, where a full turn is added. -/
  form_congr : ∀ i, ∀ ξ η : ℂ → Vec, (∀ z ≠ I, ξ z = η z) → form i ξ = form i η

namespace SourceCapping

variable {E : CappingEnds} (S : SourceCapping E)

/-- The capping operator of the source, with its unknowns and equations. -/
def toEndProblem : EndProblem :=
  ⟨S.frame, 0, S.unknowns, S.image, S.equations, S.form⟩

/-- The capping operator of the source, with its full turn added. -/
def completed : EndProblem :=
  bif E.hasFullTurn then S.toEndProblem.withFullTurn S.axis else S.toEndProblem

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- The capping operator `C` has the same orientation as that of the source: the boundary
conditions and the terms of order zero are joined, and equations that carry the orientation of `C`
correspond to the unknowns and equations of the source. -/
def Corresponds (S : SourceCapping (c.cappingEnds J)) (C : CappingOperator J c) : Prop :=
  ∀ Q, C.IsPositive Q → S.completed.HasSign
    (Supplements.endOperator C.frame C.potential Q) (radialVector J c) 1

end SourceCapping

end KnotContact

end
