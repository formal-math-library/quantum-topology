/-
The charge and the index of the bundle of the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallCharge

/-!
# Charge and index of the bundle of the wall

The bundle of the wall over the product of the sphere and the torus has the charge `1 / 2`, and the
linearised equation of anti-self-duality has the index four.  The same is true for all bundles which
are isomorphic to it, for all metrics and all connections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.charge_eq_half`: **the charge**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.hasDimension_four`: **the index**.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold MeasureTheory Metric Module
open Manifold (FlatTorus)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

namespace IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace} {r : ℝ}
  {j : OpenPartialHomeomorph M (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M}
  (h : F.IsEquivalence (wallLine r).toQuaternionBundle j U K) (hA : F.IsConnection A)
include h hA

/-- **The charge** of bundles which are isomorphic to that of the wall. -/
theorem charge_eq_half : F.charge A = 1 / 2 := by
  have h0 := (wallLine r).toQuaternionBundle.isConnection_zero
  rw [h.charge_eq hA h0, charge, integral_chargeDensity_wallLine h0]
  field_simp

/-- **The index** of the linearised equation of these bundles. -/
theorem hasDimension_four (hr : 0 ≤ r) : (0 : Perturbation F).problem.HasDimension ((), A) 4 := by
  have h1 := (wallLine r).toQuaternionBundle.isConnection_zero
  rw [h.hasDimension_iff (P := 0) h1 hA, hasDimension_iff_index_eq h1,
    ← deformationOperator_zero ⟨0, fun _ => norm_zero.le⟩, index_wallLine hr]

end IsEquivalence

end FurtherProofs.InstantonKnot.QuaternionBundle
