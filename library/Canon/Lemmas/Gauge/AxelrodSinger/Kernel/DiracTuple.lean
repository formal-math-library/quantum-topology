/-
The codifferential of a solution of the twisted Laplace equation as a solution of `d + δ`.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Codifferential
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Kernel
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Complex

/-!
# The codifferential as a part of a solution of the Dirac equation

If `Δ φ = ψ` then `z = (d + δ) φ` solves `(d + δ) z = ψ`, as both operators square to zero, and
its part below the degree of `φ` is `δ φ`.  This is read on tuples of real forms in orthonormal
parallel frames, where `d` and `δ` correspond to the twisted operators.

## Main results

* `Gauge.AxelrodSinger.AdjointFrames.exists_flatOperator_eq_toTuple`.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The sum of two maps of square zero, on the sum of their values. -/
theorem map_add_of_sq_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W] (D C T : W →ₗ[ℝ] W)
    (hT : ∀ q, T q = D q + C q) (hD : ∀ q, D (D q) = 0) (hC : ∀ q, C (C q) = 0) (p : W) :
    T (D p + C p) = D (C p) + C (D p) := by
  rw [hT, map_add, map_add, hD, hC, zero_add, add_zero]

namespace AdjointFrames

variable (F : AdjointFrames Θ B) {k : ℕ}

/-- **The codifferential of a solution of `Δ φ = ψ` is the lower part of a solution of
`(d + δ) z = ψ`.** -/
theorem exists_flatOperator_eq_toTuple [T2Space M] [T2Space G] [CompactSpace G]
    {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (hψ : IsAdjointForm Θ ψ) (hΔ : IsTwistedLaplacian Θ g o φ ψ)
    (hη : IsTwistedCodiff Θ g o φ η) :
    ∃ z w : (flatCharts g o F.flatFrames).sections,
      flatTuple w = F.toTuple ψ ∧ flatOperator g o F.flatFrames z = w ∧
      ∀ x a, flatTuple z x a k = F.toTuple η x a k := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hΔ
  obtain rfl := eq_twistedCodiff g o hφ hη
  obtain rfl := eq_twistedCodiff g o hφ ha
  obtain rfl := eq_twistedDeriv hφ hb
  have hA := isAdjointForm_twistedCodiff g o hφ
  have hB := isAdjointForm_twistedDeriv hφ
  obtain rfl := eq_twistedDeriv hA hc
  obtain rfl := eq_twistedCodiff g o hB hd
  set p := flatSection g o (F.toTuple φ) (F.isSmoothTuple_toTuple g o hφ) with hp
  refine ⟨flatDeriv g o F.flatFrames p + flatCodiff g o F.flatFrames p,
    flatSection g o _ (F.isSmoothTuple_toTuple g o hψ), rfl, ?_, fun x i => ?_⟩
  · refine (map_add_of_sq_eq_zero (flatDeriv g o F.flatFrames) (flatCodiff g o F.flatFrames)
      (flatOperator g o F.flatFrames) (fun q => flatOperator_apply q)
      (fun q => flatDeriv_flatDeriv q) (fun q => flatCodiff_flatCodiff q) p).trans ?_
    refine flatTuple_injective ?_
    show F.flatFrames.twistOp totalD (F.flatFrames.twistOp (totalCodiff g o) (F.toTuple φ)) +
        F.flatFrames.twistOp (totalCodiff g o) (F.flatFrames.twistOp totalD (F.toTuple φ)) =
      F.toTuple _
    rw [F.twistOp_totalCodiff_toTuple g o hφ, F.twistOp_totalD_toTuple hφ,
      F.twistOp_totalD_toTuple hA, F.twistOp_totalCodiff_toTuple g o hB, toTuple_add]
  · show (F.flatFrames.twistOp totalD (F.toTuple φ) x i +
        F.flatFrames.twistOp (totalCodiff g o) (F.toTuple φ) x i) k = _
    rw [F.twistOp_totalCodiff_toTuple g o hφ, F.twistOp_totalD_toTuple hφ]
    simp [toTuple, formSingle, Pi.single_eq_of_ne (show k ≠ k + 1 + 1 by omega)]

end AdjointFrames

end Gauge.AxelrodSinger

end
