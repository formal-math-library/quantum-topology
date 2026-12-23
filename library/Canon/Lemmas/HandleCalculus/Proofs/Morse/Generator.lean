/-
The field of a smooth flow.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The field of a smooth flow

A smooth action of the line on a manifold is the flow of a smooth field.

## Main results

* `HandleCalculus.exists_field_isFlowOf`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth action of the line is the flow of its velocity at time zero. -/
theorem exists_field_isFlowOf {θ : ℝ → M → M}
    (hθ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => θ p.1 p.2)
    (h0 : ∀ x, θ 0 x = x) (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) :
    ∃ Θ : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Θ x⟩ : TangentBundle (𝓡 n) M)) ∧
      IsFlowOf θ Θ := by
  set F : ℝ × M → M := fun p => θ p.1 p.2
  let Θ : M → EuclideanSpace ℝ (Fin n) := fun x =>
    mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) F (0, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
  have hd : ∀ x, HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun s => θ s x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Θ x)) := fun x => by
    have hF : MDifferentiableAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) F (0, x) :=
      (hθ (0, x)).mdifferentiableAt (by simp)
    refine (hF.hasMFDerivAt.comp (0 : ℝ)
      ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const x (0 : ℝ)))).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    show mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) F (0, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) =
      (1 : ℝ) • Θ x
    rw [one_smul]
  refine ⟨Θ, ?_, hθ, h0, hadd, fun x t => ?_⟩
  · have hone : ContMDiff (𝓡 n) 𝓘(ℝ).tangent ∞
        fun _ : M => (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) := contMDiff_const
    have hzero : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun x : M => (⟨x, 0⟩ : TangentBundle (𝓡 n) M) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) (M := M))
    have hT := ((hθ.contMDiff_tangentMap (m := ∞) le_rfl).comp
      contMDiff_equivTangentBundleProd_symm).comp (hone.prodMk hzero)
    refine hT.congr fun x => ?_
    exact Bundle.TotalSpace.ext (h0 x).symm (heq_of_eq rfl)
  · have h2 := hd (θ t x)
    have e : (fun s => θ s x) = (fun s => θ s (θ t x)) ∘ fun s => s - t :=
      funext fun s => by simp [← hadd]
    rw [← sub_self t] at h2
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have h3 := HasMFDerivAt.comp (f := fun s : ℝ => s - t) t h2 h1
    rw [← e] at h3
    exact h3.congr_mfderiv (ContinuousLinearMap.ext_ring rfl)

end HandleCalculus

end
