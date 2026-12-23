/-
Bounds of the derivatives of perturbations in square mean.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.OrderSize

/-!
# Perturbations of connections bounded in `L²_m`

The derivatives of the term of a perturbation are bounded by products of averages of derivatives of
the connection whose orders add up.  In dimension four these are in `L²`, so the term is bounded in
`L²_m` on compact sets if the connections have supports in one compact set and are bounded in
`L²_m`.

## Main result

* `FurtherProofs.PropertyP.Perturbation.exists_eLpNorm_orderSize_le`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Perturbations are bounded in `L²_m`** on compact sets, for connections with supports in one
compact set which are bounded in `L²_m`. -/
theorem Perturbation.exists_eLpNorm_orderSize_le (P : Perturbation (I := I) e q)
    (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) {S K : Set M}
    (hS : IsCompact S) (hK : IsCompact K) (B : ℝ≥0) : ∃ D : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ],
      IsConnection I q A → (∀ j, tsupport (A j) ⊆ S) →
        eLpNorm (orderSize e m A) 2 (frameVolume e) ≤ B →
          eLpNorm (orderSize e m (P.toFun A)) 2 ((frameVolume e).restrict K) ≤ D := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := P.orderSize_le m he
  set T := {A : Fin 4 → M → ℍ[ℝ] // IsConnection I q A ∧ (∀ j, tsupport (A j) ⊆ S) ∧
    eLpNorm (orderSize e m A) 2 (frameVolume e) ≤ B}
  have h (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : ∃ D : ℝ≥0, ∀ A : T,
      eLpNorm (orderSize e i A.1) (2 * ENNReal.ofReal (m / i)) (frameVolume e) ≤ D := by
    obtain ⟨D, hD⟩ := PropertyP.exists_eLpNorm_orderSize_le (κ := Fin 4) hE he hS hi him
    refine ⟨D * B, fun A => (hD A.1 (fun j => (A.2.1 j).1) A.2.2.1).trans ?_⟩
    rw [ENNReal.coe_mul]
    exact mul_le_mul' le_rfl A.2.2.2
  obtain ⟨D, hD⟩ := P.majorant.exists_eLpNorm_le (g := fun i (A : T) => orderSize e i A.1)
    hK.measure_ne_top (fun i A => measurable_orderSize he i fun j => (A.2.1 j).1) h
    fun A x R => hC A.1 x R A.2.1
  exact ⟨D, fun A hA hs hB => hD ⟨A, hA, hs, hB⟩⟩

end FurtherProofs.PropertyP
