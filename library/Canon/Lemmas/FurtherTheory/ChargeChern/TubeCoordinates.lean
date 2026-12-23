/-
Surgery on a closed 3-manifold gives a compact and metrisable manifold.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeCoordinates.Core
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Surgery on a closed 3-manifold gives a compact and metrisable manifold

## Main results

* `Manifold3.IsSurgeryMap.compactSpace_and_metrizableSpace`: surgeries are closed manifolds.
-/

universe u

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

section Surgery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {n : ℕ} {L : Knot.Link (𝓡 3) N n} {Tb : Knot.Tube L}
  {φ : N → M}

/-- Surgery on a closed 3-manifold gives a compact and metrisable manifold. -/
theorem _root_.Manifold3.IsSurgeryMap.compactSpace_and_metrizableSpace {p q : Fin n → ℤ}
    (h : Manifold3.IsSurgeryMap oN Tb p q o φ) :
    CompactSpace M ∧ TopologicalSpace.MetrizableSpace M := by
  obtain ⟨hN, -, h, r', s', he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := h
  have : CompactSpace M := Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  exact ⟨this, Manifold.metrizableSpace (𝓡 3) M⟩

end Surgery

end FurtherTheory.ChargeChern
