/-
Ends of four-orbifolds with their bundles and perturbations, and the limits of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Class
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Limits at the ends over orbifolds

An end of a four-orbifold with a bundle belongs to a closed three-orbifold with a bundle and a
perturbation of the Chern-Simons function.  The limits of solutions at the end are the classes of
critical connections of this function.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.CriticalClass`: the classes of critical connections.
* `FurtherProofs.Orbifold.QuaternionBundle.End J F`: an end with its bundle and its
  perturbation.
* `FurtherProofs.Orbifold.QuaternionBundle.End.IsSliceTermAfter`: a term of the equation is
  that of the slices far out.
* `FurtherProofs.Orbifold.QuaternionBundle.End.mean S ρ`: means of functions of the slices.
* `FurtherProofs.Orbifold.withLimits Φ x`: the connections with the limits `x` at the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- Gauge equivalence of critical connections. -/
def SliceTerm.criticalSetoid [I.Boundaryless] (S : SliceTerm F) : Setoid {A // S.IsCritical A} where
  r A B := F.IsGaugeEquivalent A.1 B.1
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

/-- The classes of critical connections. -/
abbrev SliceTerm.CriticalClass [I.Boundaryless] (S : SliceTerm F) : Type _ :=
  Quotient S.criticalSetoid

end Slice

/-- A one-form on a slice as a one-form on the cylinder. -/
abbrev liftForm : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → FormSpace := InstantonKnot.liftForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- A cylindrical end with the bundle and the perturbation of its slice. -/
structure QuaternionBundle.End (J : ModelWithCorners ℝ E' H') (F : QuaternionBundle T) where
  /-- The end. -/
  toEnd : T.End J
  /-- The bundle over the slice. -/
  bundle : QuaternionBundle toEnd.frame
  isIdentification : bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle toEnd.map
  /-- The perturbation of the Chern-Simons function. -/
  term : SliceTerm bundle

namespace QuaternionBundle.End

variable {F : QuaternionBundle T} (e : F.End J)

/-- The restriction of a connection to a slice of an end. -/
def slice (A : M → FormSpace) (t : ℝ) (y : e.toEnd.Slice) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => A (e.toEnd.map (t, y)) i.succ

/-- On the end the term `Q` of the equation is that of the slices from the time `R` on. -/
def IsSliceTermAfter [CompleteSpace E] (Q : (M → FormSpace) → M → FormSpace) (R : ℝ) : Prop :=
  ∀ A, F.IsConnection A → ∀ t y, R < e.toEnd.sign * t →
    Q A (e.toEnd.map (t, y)) = liftForm (e.term.toFun (e.slice A t) y)

/-- On the end the connection `A` is constant from the time `R` on, and of the class `x`. -/
def IsConstantAfter [J.Boundaryless] (A : M → FormSpace) (x : e.term.CriticalClass) (R : ℝ) :
    Prop :=
  ∃ B, (⟦B⟧ : e.term.CriticalClass) = x ∧ ∀ t y, R < e.toEnd.sign * t →
    A (e.toEnd.map (t, y)) = liftForm (B.1 y)

/-- The mean of the function of the slice term `S` over the times of the end, with weight `ρ`. -/
def mean (S : SliceTerm e.bundle) (ρ : ℝ → ℝ) (A : M → FormSpace) : ℝ :=
  ∫ t, ρ t * S.function (e.slice A t)

end QuaternionBundle.End

/-- The connections with the limits `x` at the ends. -/
def withLimits [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {F : QuaternionBundle T} {κ : Type*} (Φ : κ → F.End J)
    (x : ∀ k, (Φ k).term.CriticalClass) : Set (M → FormSpace) :=
  {A | ∃ A₀ R, F.IsConnection A₀ ∧ F.InClass A₀ A ∧ ∀ k, (Φ k).IsConstantAfter A₀ (x k) R}

end FurtherProofs.Orbifold
