/-
The index of operators on decaying paths with limits at both ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.DecayIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndDecay

/-!
# The index on decaying paths of operators with limits

An operator on the paths which decay at both ends, with limits without kernel at the ends, has
finite-dimensional kernel and cokernel, and its index is the spectral flow between the limits.

## Main result

* `FurtherProofs.InstantonKnot.IsPathSpace.finiteDimensional_and_index_eq`: the theorem.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (CompactResolvent SolvableOperator)
open FarTopology.InstantonClosed (boundedFlow perturbed symmOps)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T P Q : End ℝ S}
  {hT : SolvableOperator T} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {K : ℝ → End ℝ S} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {D : X → X}

/-- **The index on decaying paths** of an operator which tends to `d/dt - P` early and to `d/dt - Q`
late is the spectral flow from `-P` to `-Q`. -/
theorem IsPathSpace.finiteDimensional_and_index_eq
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    (hc : HasSmoothCore hT) (hK : IsOrderZero hT K B) (hD : IsPathOperator T K Φ D)
    (hmaps : ∀ u ∈ U₀, D u ∈ U₀) (hP : SolvableOperator P) (hP0 : Function.Injective P)
    (hQ : SolvableOperator Q) (hQ0 : Function.Injective Q)
    {Bm Bp : Completion S →L[ℝ] Completion S} (hBm : ∀ u : S, Bm u = ((T - P) u : S))
    (hBp : ∀ u : S, Bp u = ((T - Q) u : S)) (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 Bp)) {Y 𝓗 : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j A : Y →L[ℝ] 𝓗} (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗} (hι : DenseRange ι) {c : S → Y}
    (hj : ∀ u, j (c u) = ι u) {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hLP : ∀ u, perturbed j A L (c u) = ι (-(P u)))
    (hLQ : ∀ u, perturbed j A L' (c u) = ι (-(Q u))) :
    FiniteDimensional ℝ (LinearMap.ker (restrictMap (h.isLinearMap hc hK hD) hmaps)) ∧
      FiniteDimensional ℝ (U₀ ⧸ LinearMap.range (restrictMap (h.isLinearMap hc hK hD) hmaps)) ∧
        (restrictMap (h.isLinearMap hc hK hD) hmaps).index = boundedFlow j A L L' := by
  obtain ⟨μ, hμ, hgp⟩ := exists_isEndGap_of_regular hQ.toRegularOperator hQ0 hT.isSymmetric hBp
  obtain ⟨μ', hμ', hgm⟩ := exists_isEndGap_of_regular hP.toRegularOperator hP0 hT.isSymmetric hBm
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hμ)
  obtain ⟨Gm, hGm⟩ := hgm.exists_end 0 (by simpa using hμ')
  rw [zero_smul, add_zero] at hGp hGm
  have hbd (u : U₀) : (fun t => (Φ u t : Completion S)) ∈ weightedBounded (weightExponent 0 0) := by
    obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
    exact weightedBounded_weightExponent_mono (neg_nonpos.2 i.2.le) i.2.le
      (coe_mem_weightedBounded (hi ()))
  let Ψ : U₀ →ₗ[ℝ] ℝ →ᵇ Completion S :=
    { toFun := fun u => .ofNormedAddCommGroup (fun t => (Φ u t : Completion S)) (hbd u).1
        (hbd u).2.choose fun t => by simpa [weightExponent] using (hbd u).2.choose_spec t
      map_add' := fun u v => BoundedContinuousFunction.ext fun t => by simp [Completion.coe_add]
      map_smul' := fun c u => BoundedContinuousFunction.ext fun t => by simp [Completion.coe_smul] }
  rw [← index_eq_boundedFlow hT.isSymmetric hP hP0 hQ hQ0 hBm hBp hm hp hA hι hj hL hL' hLP hLQ]
  have h1 {R : End ℝ S} (hR : SolvableOperator R) :
      SpectralFlow.RegularOperator (T - R - T) := by
    rw [sub_sub_cancel_left]
    exact hR.toRegularOperator.neg
  have h2 {R : End ℝ S} (hR : Function.Injective R) (u : S) (hu : (T - R - T) u = 0) : u = 0 := by
    rw [sub_sub_cancel_left, LinearMap.neg_apply, neg_eq_zero] at hu
    exact hR (hu.trans (map_zero R).symm)
  refine index_eq_index hGp hGm hp hm _ (Ψ := Ψ) (fun u v huv => h.injective (funext fun t =>
    Completion.coe_injective S (DFunLike.congr_fun huv t)))
    (fun u => hK.isWeak ((h.solvesPath_iff hc hK hD).2 rfl)) (fun g x hx => ?_)
    (D := range ((↑) : S → Completion S)) Completion.denseRange_coe ?_
  · obtain ⟨i, hi⟩ := (h.mem_range_iff _).1 ⟨g, rfl⟩
    obtain ⟨r, hr, hxr⟩ := exists_mem_weightedBounded_of_isWeak hT.toRegularOperator hm hp hBm hBp
      (h1 hP) (h1 hQ) (h2 hP0) (h2 hQ0) i.2 (coe_mem_weightedBounded (hi ()))
      ⟨x.continuous, ‖x‖, fun t => by simpa using x.norm_coe_le_norm t⟩ hx
    obtain ⟨u, hu, hux⟩ := h.exists_apply_eq hc hK hD (i := i) (i' := ⟨r, hr.1⟩) hi
      (fun _ => ⟨hxr, (), neg_le_neg hr.2, hr.2⟩) hx
    exact ⟨u, BoundedContinuousFunction.ext hux, Subtype.ext hu⟩
  · rintro χ hχ hχc _ ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := (h.mem_range_iff _).2 ⟨⟨1, mem_Ioi.2 one_pos⟩, fun _ =>
      smul_mem_weightedPaths (hT := hT) hχ hχc s _ _⟩
    exact ⟨u, fun t => (congrArg _ (congrFun hu t)).trans (Completion.coe_smul _ _)⟩

end FurtherProofs.InstantonKnot
