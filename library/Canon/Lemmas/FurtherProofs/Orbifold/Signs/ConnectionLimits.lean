/-
The linearised equations at connections over a four-orbifold which tend to any connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms

/-!
# Linearised equations at connections with given limits

If a connection over a four-orbifold with ends is near one which is constant far out on the ends,
then the limits of the linearised equations are the extended Hessians of these constant connections.
They need not be critical.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.operator_mem_operators`: **the limits** of the
  linearised equations.
-/

open scoped Quaternion
open Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (continuous_metricSymbol metricSymbol_one)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}

/-- **The linearised equations** at connections which tend to given connections of the slices,
critical or not. -/
theorem QuaternionBundle.Ends.operator_mem_operators (hP : P.IsCylindrical W) (hl : P.metric l = 1)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (N k).bundle.IsConnection (B k)) {A A₀ : M → FormSpace} (hA : F.theory.IsField A)
    (hA₀ : F.IsConnection A₀) (hn : T.IsNear A A₀) {R : ℝ}
    (h : ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y)) :
    P.operator l A ∈ W.operators fun k => (N k).term.limitTerm (hB k) := by
  have h1 : hP.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hl
  have h2 := hP.operator_mem_endClass (l := l) hB hA hA₀ hn h
  rwa [h1, QuaternionBundle.metricOperator,
    MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one] at h2

end FurtherProofs.Orbifold
