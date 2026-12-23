/-
Cauchy–Riemann operators on functions on a punctured Riemann surface, in a nowhere zero vector
field.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.EmbeddedContact.Ends.Loops

/-!
# Cauchy–Riemann operators on a punctured surface

A Riemann surface with at least one puncture has a nowhere zero vector field `X`, and every complex
line bundle on it has a nowhere zero section.  So sections of line bundles and forms of type `(0,1)`
with values in them are functions, and the operators of Cauchy–Riemann type are
`f ↦ df(X) + i df(iX) + T f` for functions `T` with values in the real linear maps of the plane.
Near a puncture the surface has the coordinate `S + i t` of an end, where the imaginary part has
period one and the real part tends to infinity with the sign of the end.  There `X` is `∂/∂S`, up to
a number of full turns, and the operator converges to `∂/∂S + i ∂/∂t + A(t)`.

## Main definitions

* `FarFloer.Taubes.IsSurfaceField v σ l X`: the vector field `X` turns `l p` times at the end `p`.
* `FarFloer.Taubes.surfaceOperator v X T`: the operator.
* `FarFloer.Taubes.IsSurfacePotential v σ l T A`: the potential `T` has the limits `A`.
* `FarFloer.Taubes.surfaceFields v σ`, `surfaceForms v`: the functions on which the operator acts,
  and the values at points.
* `FarFloer.Taubes.HasSurfaceIndex v σ X T n`: the index of the operator.
* `FarFloer.Taubes.HasLoopIndex A n`: the Conley–Zehnder index of a nondegenerate loop.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} (v : Parametrisation M)

/-- The number `exp (2πi k t)` at a point of an end with the coordinate `S + i t`. -/
def endTurn (p : v.Domain) (σ : ℤˣ) (k : ℤ) (z : v.Domain) : ℂ :=
  exp (2 * Real.pi * k * (endCoordinate v p σ z).im * I)

/-- The vector field `X` in the chart at `z₀`, at the point with the coordinate `w`. -/
def fieldInChart (X : v.Domain → ℂ) (z₀ : v.Domain) (w : ℂ) : ℂ :=
  (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) ((chartAt ℂ z₀).symm w))
    (X ((chartAt ℂ z₀).symm w))

/-- The vector field `X` on the punctured surface is smooth and nowhere zero, and near each
puncture `p` it is `exp (2πi l t) ∂/∂S`, where `S + i t` is the coordinate of the end and `l` the
number of turns at `p`. -/
structure IsSurfaceField (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (X : v.Domain → ℂ) : Prop where
  contDiffOn (z₀ : v.Domain) : ContDiffOn ℝ ∞ (fieldInChart v X z₀)
    ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)
  ne_zero (z : v.Domain) : z ∈ v.interior → X z ≠ 0
  eventually_eq (p : v.Domain) : p ∈ v.punctures →
    ∀ᶠ z in 𝓝[≠] p, endCoordinateDeriv v p (σ p) z (X z) = endTurn v p (σ p) (l p) z

open Classical in
/-- The operator `f ↦ df(X) + i df(iX) + T f` on functions on the surface, zero at the punctures. -/
def surfaceOperator (X : v.Domain → ℂ) (T : v.Domain → ℂ →L[ℝ] ℂ) (f : v.Domain → ℂ)
    (z : v.Domain) : ℂ :=
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  if z ∈ v.punctures then 0 else df (X z) + I * df (I * X z) + T z (f z)

/-- The potential `T` is smooth off the punctures, and at each puncture it converges to the loop
`A` of symmetric maps, once `∂/∂S` is the vector field. -/
structure IsSurfacePotential (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (T : v.Domain → ℂ →L[ℝ] ℂ)
    (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior
  isSymmetricLoop (p : v.Domain) : p ∈ v.punctures → Ends.IsSymmetricLoop (A p)
  tendsto (p : v.Domain) : p ∈ v.punctures →
    Tendsto (fun z => endTurn v p (σ p) (l p) z • T z - A p (endCoordinate v p (σ p) z).im)
      (𝓝[≠] p) (𝓝 0)

/-- The functions on which the operators act: zero at the punctures, smooth off them, decaying
exponentially at the positive ends and growing less than every exponential at the negative ones. -/
def surfaceFields (σ : v.Domain → ℤˣ) : Set (v.Domain → ℂ) :=
  {f | (∀ p ∈ v.punctures, f p = 0) ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
    ∀ p ∈ v.punctures,
      (σ p = 1 → ∃ δ > 0, f =O[𝓝[≠] p] fun z => Real.exp (-δ * (endCoordinate v p (σ p) z).re)) ∧
      (σ p = -1 → ∀ ε > 0,
        f =O[𝓝[≠] p] fun z => Real.exp (-ε * (endCoordinate v p (σ p) z).re))}

/-- The real linear forms of the value at a point off the punctures. -/
def surfaceForms : Set ((v.Domain → ℂ) → ℝ) :=
  {q | ∃ z ∈ v.interior, ∃ w : ℂ →L[ℝ] ℝ, q = fun f => w (f z)}

/-- The symmetric loop `A` is nondegenerate, and `n` is the Conley–Zehnder index of the flow `Φ`
with `Φ' = i A Φ` over one period. -/
def HasLoopIndex (A : ℝ → ℂ →L[ℝ] ℂ) (n : ℤ) : Prop :=
  Ends.IsSymmetricLoop A ∧ IsNondegeneratePotential A ∧ ∃ Φ : ℝ → ℂ →L[ℝ] ℂ,
    Φ 0 = .id ℝ ℂ ∧ (∀ t, HasDerivAt Φ (I • (A t).comp (Φ t)) t) ∧
      Manifold3.conleyZehnderIndex Φ 1 = n

/-- The operator with the potential `T` has the index `n`: it has a framing with `n` more equations
than unknowns. -/
def HasSurfaceIndex (σ : v.Domain → ℤˣ) (X : v.Domain → ℂ) (T : v.Domain → ℂ →L[ℝ] ℂ)
    (n : ℤ) : Prop :=
  ∃ f : SingularInstanton.Border (v.Domain → ℂ) (v.Domain → ℂ),
    f.IsFraming (surfaceOperator v X T) (surfaceFields v σ) (surfaceFields v σ) (surfaceForms v) ∧
      (f.n : ℤ) - f.m = n

end FarFloer.Taubes
