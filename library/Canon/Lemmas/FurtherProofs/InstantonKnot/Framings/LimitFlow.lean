/-
The index of operators on decaying paths is a spectral flow.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LimitIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathFlow

/-!
# The index on decaying paths is a spectral flow

The operator `d/dt + D t` on the paths which decay at both ends has as index the spectral flow of
the operators `D t` over long intervals, if these have limits without kernel at the ends.

## Main result

* `FurtherProofs.InstantonKnot.IsPathSpace.eventually_isSpectralFlow_index`: the theorem.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (CompactResolvent IsSpectralFlow RegularOperator SolvableOperator)
open FarTopology.InstantonClosed (compactResolvent_perturbed perturbed perturbed_apply symmOps)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The negative of a solvable operator is solvable. -/
theorem solvableOperator_neg {T : End ℝ S} (hT : SolvableOperator T) : SolvableOperator (-T) where
  toRegularOperator := hT.toRegularOperator.neg
  exists_tendsto_source μ f u hu h := hT.exists_tendsto_source (-μ) (-f) u hu fun v => by
    rw [inner_neg_left]
    refine (h v).neg.congr fun n => ?_
    rw [← inner_neg_right, LinearMap.neg_apply, neg_smul, neg_sub, sub_neg_eq_add, sub_neg_eq_add,
      add_comm]

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {ι : S →ₗᵢ[ℝ] 𝓗}

/-- Bounded operators with the same differences on a dense space have the same limits. -/
theorem tendsto_of_forall_coe (hι : DenseRange ι) {X : Type*} {l : Filter X} {M : X → 𝓗 →L[ℝ] 𝓗}
    {L : 𝓗 →L[ℝ] 𝓗} {B : X → Completion S →L[ℝ] Completion S} {C : Completion S →L[ℝ] Completion S}
    {R : X → S → S} (hM : ∀ x u, M x (ι u) - L (ι u) = ι (R x u))
    (hB : ∀ x (u : S), B x u - C u = (R x u : Completion S)) (h : Tendsto B l (𝓝 C)) :
    Tendsto M l (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine hι.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  rw [_root_.sub_apply, hM, ι.norm_map, ι.norm_map, ← Completion.norm_coe (R x u), ← hB,
    ← Completion.norm_coe u]
  exact (B x - C).le_opNorm u

variable {T P Q : End ℝ S} {hT : SolvableOperator T} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → S} {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {D : X → X}

/-- **The index on decaying paths** of an operator which tends to `d/dt + P` early and to `d/dt + Q`
late is the spectral flow over long intervals. -/
theorem IsPathSpace.eventually_isSpectralFlow_index [CompleteSpace 𝓗]
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D)
    (hmaps : ∀ u ∈ U₀, D u ∈ U₀) (hr : ∀ t, RegularOperator (K t - T)) (hP : SolvableOperator P)
    (hP0 : Function.Injective P) (hQ : SolvableOperator Q) (hQ0 : Function.Injective Q)
    {Bm Bp : Completion S →L[ℝ] Completion S} (hBm : ∀ u : S, Bm u = ((P + T) u : S))
    (hBp : ∀ u : S, Bp u = ((Q + T) u : S)) (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 Bp)) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {j A : Y →L[ℝ] 𝓗} (hA : CompactResolvent j A) (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ u, j (c u) = ι u) {M : ℝ → 𝓗 →L[ℝ] 𝓗} {L L' : 𝓗 →L[ℝ] 𝓗} (hM : ∀ t, M t ∈ symmOps 𝓗)
    (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hMK : ∀ t u, perturbed j A (M t) (c u) = ι ((K t - T) u))
    (hLP : ∀ u, perturbed j A L (c u) = ι (P u)) (hLQ : ∀ u, perturbed j A L' (c u) = ι (Q u)) :
    FiniteDimensional ℝ (LinearMap.ker (restrictMap (h.isLinearMap hc hK hD) hmaps)) ∧
      FiniteDimensional ℝ (U₀ ⧸ LinearMap.range (restrictMap (h.isLinearMap hc hK hD) hmaps)) ∧
        ∀ᶠ R in atTop, IsSpectralFlow (fun t => (K t - T).toPMap ⊤) (-R) R
          (restrictMap (h.isLinearMap hc hK hD) hmaps).index := by
  obtain ⟨h1, h2, h3⟩ := h.finiteDimensional_and_index_eq hc hK hD hmaps (P := -P) (Q := -Q)
    (solvableOperator_neg hP) (neg_injective.comp hP0) (solvableOperator_neg hQ)
    (neg_injective.comp hQ0) (fun u => by rw [hBm, sub_neg_eq_add, add_comm])
    (fun u => by rw [hBp, sub_neg_eq_add, add_comm]) hm hp hA hι hj hL hL'
    (fun u => by rw [hLP, LinearMap.neg_apply, neg_neg])
    (fun u => by rw [hLQ, LinearMap.neg_apply, neg_neg])
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  have hlim {l : Filter ℝ} {L : 𝓗 →L[ℝ] 𝓗} {C : Completion S →L[ℝ] Completion S} {R : End ℝ S}
      (hR : ∀ u, perturbed j A L (c u) = ι (R u)) (hC : ∀ u : S, C u = ((R + T) u : S))
      (hl : Tendsto B l (𝓝 C)) : Tendsto M l (𝓝 L) := by
    refine tendsto_of_forall_coe hι (R := fun t u => (K t - T) u - R u) (fun t u => ?_)
      (fun t u => ?_) hl
    · rw [map_sub, ← hMK, ← hR, perturbed_apply, perturbed_apply, hj, add_sub_add_left_eq_sub]
    · rw [hK.apply_coe, hC, ← Completion.coe_sub, LinearMap.sub_apply, LinearMap.add_apply,
        sub_sub, add_comm (T u)]
  have hcont : Continuous M := continuous_iff_continuousAt.2 fun t =>
    hlim (hMK t) (fun u => by rw [hK.apply_coe, sub_add_cancel]) (B.continuous.tendsto t)
  exact eventually_isSpectralFlow hA hι hj hcont hM hr hMK hL hL' (hlim hLP hBm hm)
    (hlim hLQ hBp hp)
    (MonopoleKnot.injective_of_denseRange ι hι (surjective_of_injective hP hP0)
      (compactResolvent_perturbed hA hL) hLP)
    (MonopoleKnot.injective_of_denseRange ι hι (surjective_of_injective hQ hQ0)
      (compactResolvent_perturbed hA hL') hLQ)

end FurtherProofs.InstantonKnot
