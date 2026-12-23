/-
The weighted Sobolev space of the upper half plane with marked points, for the scale of the
distance to them, and its Cauchy-Riemann operators.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.GLUA.PointwiseOperator

/-!
# The half plane with marked points

Let `X` be a finite set of points of the closed lower half plane, among them the punctures of the
real line.  The sum of the inverse squares of the distances to the points of `X` is the density of
a measure on the upper half plane, and the inverse of its square root is a scale `r`, at most the
distance to `X` and comparable to it.  Near a real point of `X` and near infinity the metric
`|dz|² / r²` is that of a half strip, up to bounded factors, and everything is invariant under real
affine maps, so that pieces at different scales can be put together.

For a weight `w` the sections `v` with `w v` of class `W^{1,4}` are recorded by their scaled jets
`(v, r ∂v/∂x, r ∂v/∂y)`; they are the limits of the jets of smooth maps with values in given spaces
`F s` at the boundary points `s` that vanish near the real points of `X` and near infinity.

## Main definitions

* `ScaledHalfPlane.density`, `ScaledHalfPlane.scale`, `ScaledHalfPlane.area`: the geometry.
* `ScaledHalfPlane.IsMarking`, `ScaledHalfPlane.IsWeight`: the sets `X` and the weights.
* `ScaledHalfPlane.IsTest`, `ScaledHalfPlane.sections`: the sections.
* `ScaledHalfPlane.realBoundary`: the real boundary condition.
* `ScaledHalfPlane.operator`: the operator `v ↦ r (∂v/∂x + i ∂v/∂y + B v)`.
* `ScaledHalfPlane.HasEnd`, `ScaledHalfPlane.HasTop`: limits of a term of order zero at an end.
* `ScaledHalfPlane.IsInvertibleEnd`: the translation invariant operator of an end is invertible.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField GLUA.pointwiseOperator CR.realSubspace)

noncomputable section

namespace ScaledHalfPlane

instance fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- The sum of the inverse squares of the distances to the marked points. -/
def density (X : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ a ∈ X, (‖z - a‖ ^ 2)⁻¹

/-- The scale at a point, comparable to its distance to the marked points. -/
def scale (X : Finset ℂ) (z : ℂ) : ℝ :=
  (√(density X z))⁻¹

/-- The area of the upper half plane in the metric `|dz|² / r²`, times `w ^ 4`. -/
def area (X : Finset ℂ) (w : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict upperHalf).withDensity fun z => ENNReal.ofReal (w z ^ 4 * density X z)

/-- There are marked points, and none lies inside the upper half plane. -/
def IsMarking (X : Finset ℂ) : Prop :=
  X.Nonempty ∧ ∀ a ∈ X, a.im ≤ 0

/-- A positive smooth function whose logarithm has the slope `C / r` at most. -/
structure IsWeight (X : Finset ℂ) (C : ℝ) (w : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w (upperHalf \ X)
  pos : ∀ z ∈ upperHalf \ X, 0 < w z
  slope : ∀ z ∈ upperHalf \ X, scale X z * ‖fderivWithin ℝ w upperHalf z‖ ≤ C * w z

variable {d : ℕ}

/-- The value and the two scaled partial derivatives of a map. -/
def jet (X : Finset ℂ) (v : ℂ → Fin d → ℂ) (z : ℂ) : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
  (v z, scale X z • fderivWithin ℝ v upperHalf z 1,
    scale X z • fderivWithin ℝ v upperHalf z Complex.I)

/-- A map that is smooth up to the boundary, with values in `F s` there, and that vanishes near
infinity and near the marked points. -/
structure IsTest (X : Finset ℂ) (F : ℝ → Submodule ℝ (Fin d → ℂ)) (v : ℂ → Fin d → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ v upperHalf
  boundary : ∀ s : ℝ, v s ∈ F s
  support : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upperHalf \ X ∧ ∀ z ∈ upperHalf, z ∉ K → v z = 0

/-- The sections of class `W^{1,4}` for the weight `w`, with boundary values in the spaces `F s`. -/
def sections (X : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    Submodule ℝ (Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)) :=
  (Submodule.span ℝ {ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w) |
    ∃ v, IsTest X F v ∧ ξ =ᵐ[area X w] jet X v}).topologicalClosure

/-- The real boundary condition. -/
def realBoundary (d : ℕ) (_ : ℝ) : Submodule ℝ (Fin d → ℂ) :=
  CR.realSubspace d

/-- The expression `v_x + i v_y + r B v` in the scaled jet. -/
def symbol (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ) :
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  (scale X z • B z).coprod
    ((ContinuousLinearMap.id ℝ (Fin d → ℂ)).coprod
      (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)))

open Classical in
/-- The operator `v ↦ r (∂v/∂x + i ∂v/∂y + B v)`; zero if `r B` is not measurable or not
bounded. -/
def operator (X : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → Submodule ℝ (Fin d → ℂ))
    (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) :
    sections X w F →L[ℝ] Lp (Fin d → ℂ) 4 (area X w) :=
  if h : GLUA.IsBoundedField (area X w) (symbol X B) then
    (GLUA.pointwiseOperator (symbol X B) h).comp (sections X w F).subtypeL
  else 0

/-- The term of order zero of a translation invariant operator on the half plane without the
origin, in the coordinate `log z`. -/
def endTerm (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (z : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  ((starRingEnd ℂ) z)⁻¹ • T z.arg

/-- The translation invariant operator with the continuous term `T` and real boundary values is
invertible. -/
def IsInvertibleEnd (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop :=
  ContinuousOn T (Icc 0 Real.pi) ∧
    Function.Bijective (operator {0} (fun _ => 1) (realBoundary d) (endTerm T))

/-- The term of order zero `B` tends to the translation invariant one with the term `T` at the real
point `a`. -/
def HasEnd (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (a : ℂ)
    (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z ∈ upperHalf, z ≠ a → ‖z - a‖ ≤ δ →
    ‖(starRingEnd ℂ) (z - a) • B z - T (z - a).arg‖ ≤ ε

/-- The term of order zero `B` tends to the translation invariant one with the term `T` at
infinity. -/
def HasTop (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ)
    (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → ‖(starRingEnd ℂ) z • B z - T z.arg‖ ≤ ε

/-- The term of order zero that the weight `w` takes off: `w (∂ + B) w⁻¹ = ∂ + B - (∂ w) / w`. -/
def weightTerm (w : ℂ → ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  (((w z : ℂ)⁻¹) * (fderivWithin ℝ w upperHalf z 1 +
    Complex.I * fderivWithin ℝ w upperHalf z Complex.I)) • ContinuousLinearMap.id ℝ (Fin d → ℂ)

end ScaledHalfPlane

end
