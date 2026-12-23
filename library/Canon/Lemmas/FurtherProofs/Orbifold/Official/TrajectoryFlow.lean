/-
The index of a trajectory over a closed bifold as a spectral flow.
-/
import Canon.Lemmas.InstantonFloer.MapIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DecayingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.SpectralFlow

/-!
# The index of a trajectory as a spectral flow

A trajectory between non-degenerate connections on a marked bundle over a closed bifold has an
index, and this is the spectral flow of the perturbed Hessians along the trajectory.

## Main result

* `FurtherProofs.Orbifold.Official.exists_hasIndex_isSpectralFlow`
-/

open scoped ContDiff
open Filter Module InstantonWeb GaugeAnalysis
open FarTopology.Excision (restrictToCharts)
open FurtherProofs.InstantonKnot (isDirac_neg)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {B α β : FrameOneForm A} {hB : P.IsConnection B} {U w : Set M}
  {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))}
  {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)

include hS

/-- The perturbed Hessian at a non-degenerate connection has no kernel. -/
theorem injective_hessian (hα : P.IsConnection α) (hn : IsNondegenerate g π L α) :
    Function.Injective (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) :=
  (injective_iff_map_eq_zero _).2 fun v hv => (isNondegenerate_iff g ho hA hB hS hα).1 hn v
    fun p => congrArg (fun u : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs => (u p).1)
      hv

/-- **The index of a trajectory** between non-degenerate connections is the spectral flow of the
perturbed Hessians. -/
theorem exists_hasIndex_isSpectralFlow (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β) {C : ℝ → FrameOneForm A}
    (h : InstantonWeb.IsFlowLine g π L α β C) : ∃ n : ℤ, (∀ d, HasIndex g π L C d ↔ d = n) ∧
      ∀ᶠ R in atTop, SpectralFlow.IsSpectralFlow (fun t => (S.hessian (isConnection_toForm g ho hA hB
        (isOneForm_sub (h.1 t) hB))).toPMap ⊤) (-R) R n := by
  have ht := isTrajectory_of_isFlowLine g ho hA hB hS hα hβ h
  have h0 : (quaternionBundle g ho hA hB).IsConnection 0 :=
    ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd₀⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hd := isDirac_neg hd₀
  have hD := isPathOperator_linearizedOperator g ho hA hB hS hd ht.isFlowLine.isConnectionPath h.1
  simp only [← sub_eq_add_neg] at hD
  obtain ⟨f, hf, h1, h2, h3⟩ := ht.exists_linearMap_isSpectralFlow finrank_euclideanSpace_fin _ _
    (injective_hessian hS hα hnα) (injective_hessian hS hβ hnβ) (h0 := h0) hd
    (isPathSpace_decayingSections g ho hA hB hd) hD
  refine ⟨f.index, fun d => (hasIndex_iff_index fun u t i x hx => ?_).trans
    ⟨fun h => h.2.2.symm, fun h => ⟨h1, h2, h.symm⟩⟩, h3⟩
  simp [hf, restrictToCharts, hx]

end FurtherProofs.Orbifold.Official
