/-
The charge of solutions on long necks, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Charge

/-!
# The charge on necks over orbifolds

On a neck of a four-orbifold let some Riemannian metric be a product and let the perturbation be a
slice term.  Then the charge of a solution on the neck is at least minus twice the bound of the
slice term, whatever the length of the neck.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.neg_le_setIntegral_chargeDensity`: the
  charge on a neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame J N 3} {F' : QuaternionBundle T'}

/-- **The charge on a neck** is at least minus twice the bound of the slice term, for any length of
the neck. -/
theorem QuaternionBundle.IsSolution.neg_le_setIntegral_chargeDensity {G : T.Stretch}
    {A : M → FormSpace} {P : (M → FormSpace) → M → FormSpace}
    (h : (F.stretch G).IsSolution P (G.components A)) {j : OpenPartialHomeomorph (ℝ × N) M}
    (hj : F'.toMetricBundle.cylinder.IsIdentification (F.stretch G).toMetricBundle j) {O : Set ℝ}
    (hO : j.source = O ×ˢ univ) (hO' : O.OrdConnected) {K : Set M} (hK : IsCompact K)
    (hjK : j.target ⊆ K) (S : SliceTerm F') (hP : ∀ p ∈ j.source, ∀ i : Fin 3,
      P (G.components A) (j p) i.succ = S.toFun (timeSlice (G.components A ∘ j) p.1) p.2 i) :
    -(2 * (S.bound : ℝ)) ≤ ∫ x in j.target, F.chargeDensity A x ∂T.volume := by
  have h1 := (continuous_chargeDensity h.isConnection).continuousOn.integrableOn_compact
    (μ := (T.stretch G).volume) hK
  have h2 := (h.setIntegral_sum_sq_le (h1.mono_set hjK) hj hO hO' S hP).2
  rw [setIntegral_chargeDensity_stretch G ((F.isConnection_components G).1 h.isConnection)
    j.open_target.measurableSet] at h2
  have h3 : 0 ≤ ∫ x in j.target, ∑ i : Fin 3,
      ‖(F.stretch G).curvature (G.components A) 0 i.succ x‖ ^ 2 ∂(T.stretch G).volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

end FurtherProofs.Orbifold
