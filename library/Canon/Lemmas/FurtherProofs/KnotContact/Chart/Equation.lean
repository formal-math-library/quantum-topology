/-
The equation of holomorphic maps near a given map of the half plane.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Bend
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Space

/-!
# The equation near a map

In the bent charts along a map `u` a map near `u` is a section `v` with values in `ℂ³`.  If the
complex structure of the domain is moved, so that `∂/∂x + τ ∂/∂y` takes the place of
`∂/∂x + i ∂/∂y`, the section of a holomorphic map solves `∂v/∂x + a ∂v/∂y + b = 0`, with
coefficients that depend on the values of `v` and `τ`, of `u` and of its derivatives only.  They
commute with the scalings of the covectors, so they are bounded as soon as `u` is bounded in the
cylindrical metric.

## Main definitions

* `KnotContact.turn J x τ`: multiplication by the complex number `τ`.
* `KnotContact.leadTerm N J x τ v`, `KnotContact.lowTerm N J x X Y τ v`: the coefficients.
* `KnotContact.linearTerm N J u z`: the term of order zero of the equation linearised at `v = 0`.
* `KnotContact.IsBoundedMap L X C u`: the maps `u`.
* `KnotContact.IsTwist X C τ`: the complex structures of the domain, depending on an unknown.
* `KnotContact.IsEquation N J X u τ c`: the coefficients as those of a quasilinear map.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal
open FloerAnalysis (GLUB.Coefficients)

noncomputable section

namespace KnotContact

/-- Multiplication by the complex number `τ` in the structure `J` at `x`. -/
def turn (J : Phase → Phase →L[ℝ] Phase) (x : Phase) (τ : ℂ) : Phase →L[ℝ] Phase :=
  τ.re • ContinuousLinearMap.id ℝ Phase + τ.im • J x

variable (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase)

/-- The coefficient of `∂v/∂y` at a point that the given map sends to `x`. -/
def leadTerm (x : Phase) (τ : ℂ) (v : Vec) : Vec →L[ℝ] Vec :=
  (fderiv ℝ (nearby N J x) v).inverse.comp
    ((turn J (nearby N J x v) τ).comp (fderiv ℝ (nearby N J x) v))

/-- The term without derivatives of `v` at a point that the given map sends to `x`, where its
partial derivatives are `X` and `Y`. -/
def lowTerm (x X Y : Phase) (τ : ℂ) (v : Vec) : Vec :=
  (fderiv ℝ (nearby N J x) v).inverse (fderiv ℝ (fun y => nearby N J y v) x X +
    turn J (nearby N J x v) τ (fderiv ℝ (fun y => nearby N J y v) x Y))

/-- The term of order zero at `z` of the equation linearised at the map `u`. -/
def linearTerm (u : ℂ → Phase) (z : ℂ) : Vec →L[ℝ] Vec :=
  fderiv ℝ (lowTerm N J (u z) (fderivWithin ℝ u upperHalf z 1)
    (fderivWithin ℝ u upperHalf z Complex.I) Complex.I) 0

/-- A map of the half plane without the marked points, with boundary on `L`, whose values and
derivatives at the scale are bounded by `C` in the cylindrical metric. -/
structure IsBoundedMap (L : Set Phase) (X : Finset ℂ) (C : ℝ) (u : ℂ → Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u (upperHalf \ X)
  fibre_ne_zero : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0
  norm_le : ∀ z ∈ upperHalf \ X, ‖(u z).1‖ ≤ C
  gradient_le : ∀ z ∈ upperHalf \ X,
    ScaledHalfPlane.scale X z * Compactness.gradientSize upperHalf u z ≤ C
  boundary : ∀ s : ℝ, (s : ℂ) ∉ X → u s ∈ L

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Complex structures of the domain that depend smoothly on the point and on an unknown of norm
less than one, with derivatives in the unknown bounded by `C`. -/
structure IsTwist (X : Finset ℂ) (C : ℝ) (τ : ℂ → U → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun a : ℂ × U => τ a.1 a.2) ((upperHalf \ X) ×ˢ ball 0 1)
  norm_le : ∀ z ∈ upperHalf \ X, ∀ q ∈ ball (0 : U) 1, ‖τ z q‖ ≤ C
  norm_fderiv_le : ∀ z ∈ upperHalf \ X, ∀ q ∈ ball (0 : U) 1, ‖fderiv ℝ (τ z) q‖ ≤ C
  norm_fderiv_fderiv_le : ∀ z ∈ upperHalf \ X, ∀ q ∈ ball (0 : U) 1,
    ‖fderiv ℝ (fderiv ℝ (τ z)) q‖ ≤ C

/-- `c` are the coefficients of the equation near `u`, at the scale, for the structure `J` and the
complex structures `τ` of the domain, which depend on an unknown in `U`. -/
structure IsEquation {μ : Measure ℂ} {p : ℝ≥0∞} (X : Finset ℂ) (u : ℂ → Phase) (τ : ℂ → U → ℂ)
    (c : GLUB.Coefficients μ p (Vec × U)) : Prop where
  a_eq : ∀ z ∈ upperHalf \ X, ∀ v ∈ closedBall (0 : Vec × U) c.radius,
    c.a z v = (leadTerm N J (u z) (τ z v.2) v.1).prodMap 0
  b_eq : ∀ z ∈ upperHalf \ X, ∀ v ∈ closedBall (0 : Vec × U) c.radius,
    c.b z v = (lowTerm N J (u z) (ScaledHalfPlane.scale X z • fderivWithin ℝ u upperHalf z 1)
      (ScaledHalfPlane.scale X z • fderivWithin ℝ u upperHalf z Complex.I) (τ z v.2) v.1, 0)

end KnotContact

end
