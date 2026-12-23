/-
The flow of operators with compact resolvent on the completion of a dense space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompactInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Flows on the completion

Let a space with a scalar product lie isometrically and densely in a Hilbert space, and let two
operators with compact resolvent map it to itself, the first one onto.  The flow between them is the
flow on the completion of the space, where the first operator is given by its inverse.

## Main result

* `FurtherProofs.MonopoleKnot.boundedFlow_completion`: the flow on the completion.
-/

open Set AffineMap Module UniformSpace
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder SpectralFlow
open SpectralFlow.CompactResolvent

variable {X 𝓗 S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup S] [InnerProductSpace ℝ S] {j A : X →L[ℝ] 𝓗}

/-- The flow from a perturbed operator. -/
theorem boundedFlow_perturbed_zero (L M : 𝓗 →L[ℝ] 𝓗) :
    boundedFlow j (perturbed j A L) 0 M = boundedFlow j A L (L + M) :=
  segmentFlow_congr j fun t => ContinuousLinearMap.ext fun a => by
    simp only [perturbed_apply, lineMap_apply_module', sub_zero, add_zero, add_sub_cancel_left,
      add_apply, smul_apply]
    abel

variable (ι : S →ₗᵢ[ℝ] 𝓗) (hι : DenseRange ι) {J : S → X} {T : End ℝ S}
  (hs : Function.Surjective T)
include hι hs

/-- An operator which maps a dense space onto itself has no kernel. -/
theorem injective_of_denseRange (hA : CompactResolvent j A) (hT : ∀ u, A (J u) = ι (T u)) :
    Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun a ha => hA.injective ?_
  have h : (fun v => ⟪j a, v⟫) = fun _ => 0 := hι.equalizer (by fun_prop) continuous_const
    (funext fun u => by
      obtain ⟨w, rfl⟩ := hs u
      rw [Function.comp_apply, ← hT, ← hA.symm, ha, inner_zero_left]
      rfl)
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  exact congrFun h (j a)

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The flow on the completion** of a dense space. -/
theorem boundedFlow_completion (hA : CompactResolvent j A) {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗)
    (hL' : L' ∈ symmOps 𝓗) (hJ : ∀ u, j (J u) = ι u) {T' : End ℝ S}
    (hT : ∀ u, perturbed j A L (J u) = ι (T u)) (hT' : ∀ u, perturbed j A L' (J u) = ι (T' u))
    {D K : Completion S →L[ℝ] Completion S} (hDc : IsCompactOperator D)
    (hDs : (D : End ℝ (Completion S)).IsSymmetric) (hDi : Function.Injective D)
    (hD : ∀ u : S, D (T u : Completion S) = (u : Completion S))
    (hK : ∀ u : S, K (u : Completion S) = (T' u : Completion S) - (T u : Completion S)) :
    boundedFlow D (.id ℝ (Completion S)) 0 K = boundedFlow j A L L' := by
  let U : Completion S ≃ₗᵢ[ℝ] 𝓗 := (LinearEquiv.refl ℝ S).extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap ι.toLinearMap Completion.denseRange_coe hι fun u => by simp
  have hU : ∀ u : S, U (u : Completion S) = ι u := fun u =>
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℝ S) Completion.toComplₗᵢ.toLinearMap
      ι.toLinearMap _ _ _ u
  have hP := compactResolvent_perturbed hA hL
  set P := perturbed j A L
  have hPb : Function.Bijective P := by
    have h1 := hP.bijective_of_injective (c := 0)
    rw [zero_smul, sub_zero] at h1
    exact h1 (injective_of_denseRange ι hι hs hP hT)
  let R := equivOfBijective hPb
  have hR : ∀ v, j (R.symm (U v)) = U (D v) := fun v => by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      obtain ⟨w, rfl⟩ := hs u
      rw [hD, hU, hU, ← hT, ← hJ]
      exact congrArg j (R.symm_apply_apply (J w))
  have hi : Intertwines D (.id ℝ (Completion S)) j P U 0 :=
    ⟨fun v => ⟨R.symm (U v), hR v, (R.apply_symm_apply (U v)).trans (by simp)⟩, fun a =>
      ⟨U.symm (P a), by
        rw [← hR, U.apply_symm_apply]
        exact congrArg j (R.symm_apply_apply a).symm⟩⟩
  have hM : L' - L ∈ symmOps 𝓗 := fun v w => by
    simp only [sub_apply, inner_sub_left, inner_sub_right, hL v w, hL' v w]
  have h1 := hi.boundedFlow_map (compactResolvent_inverse hDc hDs hDi) hP zero_mem_symmOps hM
  rw [boundedFlow_perturbed_zero, add_sub_cancel] at h1
  rw [← h1]
  congr 1
  · ext v
    simp
  · ext v
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      refine U.injective ?_
      have h2 := hT u
      have h3 := hT' u
      rw [perturbed_apply, hJ] at h2 h3
      rw [hK, map_sub, hU, hU, ← h2, ← h3]
      simp [hU]

end FurtherProofs.MonopoleKnot
