/-
Linear equations on punctured surfaces and on the cylinder with further unknowns and equations.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SlowPath
import Canon.Lemmas.FloerApplications.Taubes.Surface.CircularEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders

/-!
# Linear equations with further unknowns and equations

The linear equation `dk(Y) + i dk(iY) = B (k, dk)` on a punctured surface becomes uniquely solvable
if finitely many further unknowns and equations are added, which are given by functions. The same
holds for the equation `∂k/∂s + i ∂k/∂t + A k = 0` on the cylinder. Such an equation on the cylinder
can be attached to an end of the surface.

## Main definitions

* `FarFloer.Taubes.ValueBorder D`: further unknowns and equations, given by functions on `D`.
* `FarFloer.Taubes.SurfaceSystem v`, `FarFloer.Taubes.CylinderSystem`: the equations.
* `FarFloer.Taubes.SurfaceSystem.IsRegular`, `FarFloer.Taubes.CylinderSystem.IsRegular`: they are
  uniquely solvable.
* `FarFloer.Taubes.SurfaceSystem.attach`: an equation on the cylinder is attached to an end.
-/

universe u

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- Further unknowns and equations that are given by functions. -/
structure ValueBorder (D : Type*) where
  /-- The number of unknowns. -/
  m : ℕ
  /-- The number of equations. -/
  n : ℕ
  /-- The functions of the unknowns. -/
  unknown : Fin m → D → ℂ
  /-- The functions of the equations. -/
  equation : Fin n → D → ℂ

namespace ValueBorder

variable {D : Type*} (b c : ValueBorder D)

/-- The unknowns and equations of `b` and then those of `c`. -/
def append : ValueBorder D :=
  ⟨b.m + c.m, b.n + c.n, Fin.append b.unknown c.unknown, Fin.append b.equation c.equation⟩

/-- Each function of `b` is followed by its multiple by `i`. -/
def double : ValueBorder D :=
  ⟨b.m * 2, b.n * 2, fun i p => I ^ (i.modNat : ℕ) * b.unknown i.divNat p,
    fun i p => I ^ (i.modNat : ℕ) * b.equation i.divNat p⟩

end ValueBorder

section Cylinder

/-- A function on the plane, of period one in the second variable, as a function on the
cylinder. -/
def onCylinder {W : Type*} (f : ℝ × ℝ → W) (p : ℝ × Circle) : W :=
  f (p.1, arg p.2 / (2 * Real.pi))

open Classical in
/-- A square integrable function on the cylinder. -/
def cylinderVector (f : ℝ × ℝ → ℂ) : CylinderSquare :=
  if h : MemLp (onCylinder f) 2 circleMetric.cylinder.volume then h.toLp _ else 0

open Classical in
/-- The operator `∂/∂s + i ∂/∂t + a` on functions of class `L²_1` on the cylinder. -/
def periodicMap (a : ℝ × ℝ → ℂ →L[ℝ] ℂ) : CylinderSobolev →L[ℝ] CylinderSquare :=
  (MetricBundle.trivial circleMetric.cylinder ℂ).diracOperator ![.id ℝ ℂ, mulI]
    (if h : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume then fieldMulL _ _ h else 0)

/-- The equation `∂k/∂s + i ∂k/∂t + a k = 0` on the cylinder with further unknowns and equations.
For small and for large `s` the term `a` does not depend on `s`. -/
structure CylinderSystem where
  /-- The term `a`. -/
  term : ℝ × ℝ → ℂ →L[ℝ] ℂ
  /-- The term for small and for large `s`. -/
  limit : ℤˣ → ℝ → ℂ →L[ℝ] ℂ
  /-- The further unknowns and equations. -/
  border : ValueBorder (ℝ × ℝ)

namespace CylinderSystem

variable (ℓ : CylinderSystem)

/-- The operator with further unknowns and equations. -/
def operator : CylinderSobolev × (Fin ℓ.border.m → ℝ) →L[ℝ]
    CylinderSquare × (Fin ℓ.border.n → ℝ) :=
  borderedBy (periodicMap ℓ.term) (fun i => cylinderVector (ℓ.border.unknown i))
    (fun i => (innerSL ℝ (cylinderVector (ℓ.border.equation i))).comp
      (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue) 0

/-- The system is constant for small and for large `s`, where it has no solutions on the circle, and
uniquely solvable, with an even number of unknowns. -/
structure IsRegular : Prop where
  continuous : Continuous ℓ.term
  contDiff (s : ℝ) : ContDiff ℝ ∞ fun t => ℓ.term (s, t)
  periodic (s t : ℝ) : ℓ.term (s, t + 1) = ℓ.term (s, t)
  isSymmetricLoop (σ : ℤˣ) : Ends.IsSymmetricLoop (ℓ.limit σ)
  isNondegeneratePotential (σ : ℤˣ) : IsNondegeneratePotential (ℓ.limit σ)
  exists_eq : ∃ R : ℝ, ∀ (σ : ℤˣ) (s t : ℝ), R ≤ σ * s → ℓ.term (s, t) = ℓ.limit σ t
  border (f : ℝ × ℝ → ℂ) : f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation →
    Continuous f ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∃ R : ℝ, ∀ s t, R ≤ |s| → f (s, t) = 0
  even : Even ℓ.border.m
  isInvertible : ℓ.operator.IsInvertible

/-- The functions `k` are read at another time `t` and in a frame that turns. -/
def turn (θ : ℝ) (u : ℝ → ℂ) : CylinderSystem :=
  let f (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := conj (u p.2) * g (p.1, p.2 + θ)
  ⟨fun p => framedLoop 1 θ u (fun t => ℓ.term (p.1, t)) p.2, fun σ => framedLoop 1 θ u (ℓ.limit σ),
    ℓ.border.m, ℓ.border.n, fun i => f (ℓ.border.unknown i), fun i => f (ℓ.border.equation i)⟩

end CylinderSystem

end Cylinder

/-- The equation `dk(Y) + i dk(iY) = B (k, dk)` on a punctured surface with further unknowns and
equations. -/
structure SurfaceSystem {M : Type u} (v : Parametrisation M) where
  /-- The term `B`. -/
  term : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ
  /-- Its limits at the punctures. -/
  limit : v.Domain → ℝ → ℂ →L[ℝ] ℂ
  /-- The further unknowns and equations. -/
  border : ValueBorder v.Domain

variable {M : Type u} {v : Parametrisation M}

section Operator

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)

open Classical in
/-- A square integrable function on the surface. -/
def squareVector (f : v.Domain → ℂ) : SquareField hY :=
  if h : MemLp (fun z : surface v => f z) 2 (surfaceMetric hY).volume then h.toLp _ else 0

/-- The integral of the product with a function. -/
def squareForm (f : v.Domain → ℂ) : SobolevField hY →L[ℝ] ℝ :=
  (innerSL ℝ (squareVector hY f)).comp (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue

end Operator

namespace SurfaceSystem

variable (S : SurfaceSystem v)

section Operator

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)

/-- The operator with further unknowns and equations. -/
def operator (hB : IsBoundedTerm v S.term) : SobolevField hY × (Fin S.border.m → ℝ) →L[ℝ]
    SquareField hY × (Fin S.border.n → ℝ) :=
  borderedBy (termOperator hY hB) (fun i => squareVector hY (S.border.unknown i))
    (fun i => squareForm hY (S.border.equation i)) 0

/-- The derivatives in the term are small, its limits have no solutions on the circle, and the
system is uniquely solvable, with an even number of unknowns and with the bound `κ`. -/
structure IsRegular (κ : ℝ) : Prop where
  isBoundedTerm : IsBoundedTerm v S.term
  norm_le (z : v.Domain) (P : ℂ × ℂ) : z ∈ v.interior → ‖S.term z (0, P)‖ ≤ 1 / 4 * ‖P‖
  isSymmetricLoop (p : v.Domain) : p ∈ v.punctures → Ends.IsSymmetricLoop (S.limit p)
  isNondegeneratePotential (p : v.Domain) : p ∈ v.punctures → IsNondegeneratePotential (S.limit p)
  hasEndLoops : HasEndLoops σ l S.limit S.term
  even : Even S.border.m
  isInvertible : (S.operator hY isBoundedTerm).IsInvertible
  pos : 0 < κ
  le_norm : ∀ x, κ * ‖x‖ ≤ ‖S.operator hY isBoundedTerm x‖

end Operator

variable (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (p : v.Domain)

open Classical in
/-- The system on the cylinder is attached to the end at `p`, at the distance `x`. -/
def attach (x : ℝ) (ℓ : CylinderSystem) : SurfaceSystem v :=
  let U (z : v.Domain) : ℂ := conj (endTurn v p (σ p) (l p) z)
  let q (z : v.Domain) : ℝ × ℝ :=
    let ζ := endCoordinate v p (σ p) z
    (ζ.re - (σ p : ℤ) * x, ζ.im)
  ⟨fun z => S.term z + indicator (chartAt ℂ p).source (fun z =>
      (U z • (ℓ.limit (-σ p) (q z).2 - ℓ.term (q z))).comp (.fst ℝ ℂ (ℂ × ℂ))) z,
    update S.limit p (ℓ.limit (σ p)),
    S.border.append ⟨ℓ.border.m, ℓ.border.n,
      fun i => indicator (chartAt ℂ p).source fun z => U z * ℓ.border.unknown i (q z),
      fun i => indicator (chartAt ℂ p).source fun z => ℓ.border.equation i (q z)⟩⟩

/-- From the distance `R` on the end at `p` is close to its limit, and the functions of the further
unknowns and equations are zero there. -/
def IsClose (R ε : ℝ) : Prop :=
  ∀ z ∈ (chartAt ℂ p).source, z ≠ p → R ≤ (σ p : ℤ) * (endCoordinate v p (σ p) z).re →
    (∀ q, ‖endTurn v p (σ p) (l p) z * S.term z q + S.limit p (endCoordinate v p (σ p) z).im q.1‖ ≤
      ε * ‖q‖) ∧ (∀ i, S.border.unknown i z = 0) ∧ ∀ i, S.border.equation i z = 0

end SurfaceSystem

end FarFloer.Taubes
