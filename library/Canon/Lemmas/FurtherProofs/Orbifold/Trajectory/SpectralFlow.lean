/-
The linearised flow equation along a trajectory and the spectral flow of the perturbed Hessians.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LimitFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.PathSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Ends

/-!
# The index along a trajectory is a spectral flow

Let a trajectory of a perturbed Chern-Simons function over a closed orbifold join two connections
whose perturbed Hessians have no kernel.  On the paths which decay at both ends the linearised flow
equation has finite-dimensional kernel and cokernel, and its index is the spectral flow of the
perturbed Hessians along the trajectory.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_linearMap_isSpectralFlow`
-/

open scoped Quaternion
open Set Filter Module
open FurtherProofs.InstantonKnot (IsPathOperator hasSmoothCore_of_isDirac inner_pairSymbol
  isDiracSymbol_pairSymbol)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceTerm.IsTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The index along a trajectory** between connections without kernel is the spectral flow of the
perturbed Hessians. -/
theorem exists_linearMap_isSpectralFlow (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3)
    (hX : F.IsConnection X) (hY : F.IsConnection Y) (hX0 : Function.Injective (S.hessian hX))
    (hY0 : Function.Injective (S.hessian hY)) {h0 : F.IsConnection 0} {p q}
    (hd : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian h0.1) p q) {V : Type*}
    [AddCommGroup V] [Module ℝ V] {U₀ : Submodule ℝ V}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs}
    (hU : IsPathSpace hd.solvableOperator Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ))
      fun i _ => (i : ℝ)) {D : V → V}
    (hD : IsPathOperator (-F.hessian h0.1)
      (fun t => S.hessian (h.isFlowLine.isConnectionPath.isConnection t) - F.hessian h0.1) Φ D) :
    ∃ f : U₀ →ₗ[ℝ] U₀, (∀ u, f u = D u) ∧ FiniteDimensional ℝ f.ker ∧
      FiniteDimensional ℝ (U₀ ⧸ f.range) ∧ ∀ᶠ R in atTop, SpectralFlow.IsSpectralFlow
        (fun t => (S.hessian (h.isFlowLine.isConnectionPath.isConnection t)).toPMap ⊤) (-R) R
          f.index := by
  have hp := h.isFlowLine.isConnectionPath
  obtain ⟨B, hB⟩ := S.exists_isOrderZero_hessian h0 hp (h.exists_orderSize_path_le hE) hd
  have hc := hasSmoothCore_of_isDirac hd
  have hU' : InstantonKnot.IsPathSpace hd.solvableOperator Φ _ _ := ⟨hU.injective, hU.mem_range_iff⟩
  have hmaps : ∀ u ∈ U₀, D u ∈ U₀ := fun u hu => by
    obtain ⟨w, hw⟩ := hU.exists_solvesPath hc hB ⟨u, hu⟩
    exact (congrArg (· ∈ U₀) (hD ⟨u, hu⟩ w hw)).mpr w.2
  obtain ⟨Bm, hBm⟩ := S.exists_coe_hessian_sub hX h0
  obtain ⟨Bp, hBp⟩ := S.exists_coe_hessian_sub hY h0
  have hF := F.isParallelSymbol_imaginaryPairs.compactResolvent_zero isDiracSymbol_pairSymbol
    inner_pairSymbol
  choose M hM using fun t => S.exists_isExtension_hessian (hp.isConnection t)
  obtain ⟨L₁, hL₁⟩ := S.exists_isExtension_hessian hX
  obtain ⟨L₂, hL₂⟩ := S.exists_isExtension_hessian hY
  have hs {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : F.IsConnection Z) :=
    SliceTerm.solvableOperator_hessian (S := S) hZ
  have hKT (t : ℝ) : S.hessian (hp.isConnection t) - F.hessian h0.1 - -F.hessian h0.1 =
      S.hessian (hp.isConnection t) := by
    rw [sub_neg_eq_add, sub_add_cancel]
  have key := hU'.eventually_isSpectralFlow_index hc hB hD hmaps (P := S.hessian hX)
    (Q := S.hessian hY) (fun t => (hKT t).symm ▸ (hs (hp.isConnection t)).toRegularOperator) (hs hX)
    hX0 (hs hY) hY0 (fun u => by rw [hBm, sub_eq_add_neg]) (fun u => by rw [hBp, sub_eq_add_neg])
    (S.tendsto_hessian_sub hp hX hB.apply_coe hBm (h.tendstoUniformly_ends hE).1)
    (S.tendsto_hessian_sub hp hY hB.apply_coe hBp (h.tendstoUniformly_ends hE).2) hF
    SmoothSection.denseRange_toLp SmoothSection.jetValue_jet
    (fun t => (hM t).mem_symmOps hF (hs (hp.isConnection t)).isSymmetric)
    (hL₁.mem_symmOps hF (hs hX).isSymmetric) (hL₂.mem_symmOps hF (hs hY).isSymmetric)
    (fun t u => by rw [(hM t).perturbed_jet, hKT]) hL₁.perturbed_jet hL₂.perturbed_jet
  simp only [hKT] at key
  exact ⟨_, fun u => rfl, key⟩

end FurtherProofs.Orbifold.SliceTerm.IsTrajectory
