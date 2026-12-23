/-
Local functionals cut off by functions.
-/
import Canon.Lemmas.FurtherTheory.BV.LocalFunctional

/-!
# Cut-off local functionals

A local functional sees an array only near the diagonal, and multiplying it by a function keeps it
local.  Where the function is one near a point of the diagonal, the first derivative at that point
stays the same.

## Main results

* `BVTheory.IsLocalFunctional.apply_eq_of_forall_diag`: only the diagonal matters.
* `BVTheory.IsLocalFunctional.isLocalFunctional_mulFunctional`: the product is local.
* `BVTheory.IsLocalFunctional.firstDerivative_mulFunctional`: the derivative at a point.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {E : FieldBundle n M} {μ : Measure M} {k r : ℕ}

omit [MeasurableSpace M] in
/-- An operator on the products with a smooth function is differential of the same order. -/
theorem IsDiffOpOfOrder.comp_mul_fun {D : Kernel E k → (Fin k → M) → ℝ}
    (hD : IsDiffOpOfOrder (powModel n k) r D) {φ : (Fin k → M) → ℝ}
    (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ) :
    IsDiffOpOfOrder (powModel n k) r fun s => D (φ • s) :=
  hD.pullback
    ({ toFun := fun s => φ • s
       map_add' := fun _ _ => smul_add _ _ _
       map_smul' := fun c s => smul_comm φ c s } : Kernel E k →ₗ[ℝ] Kernel E k)
    LinearMap.id id (fun _ hg => IsSmoothKernel.mul_fun (E := E) hg hφ) (fun _ hw => hw)
    (fun _ hf => hf)
    (fun f s => smul_comm φ f s) fun _ _ => rfl

namespace IsLocalFunctional

/-- **A local functional sees test arrays only near the diagonal.** -/
theorem apply_eq_of_forall_diag [T2Space M] [IsManifold (𝓡 n) ∞ M] {F : Functional E k}
    (h : IsLocalFunctional μ F) {s t : Kernel E k} (hs : IsTestKernel s) (ht : IsTestKernel t)
    (he : ∀ x : M, s =ᶠ[𝓝 fun _ => x] t) : F s = F t := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  rw [hFD s hs, hFD t ht]
  exact integral_congr_ae (.of_forall fun x => hD.apply_congr_nhds hs.1 ht.1 (he x))

/-- The product of a local functional with a smooth function of compact support is local. -/
theorem isLocalFunctional_mulFunctional {F : Functional E k} (h : IsLocalFunctional μ F)
    {φ : (Fin k → M) → ℝ} (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : IsCompact (tsupport φ)) : IsLocalFunctional μ (mulFunctional φ F) := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  exact ⟨fun s => D (φ • s), ⟨r, hD.comp_mul_fun hφ⟩, fun s hs => by
    rw [mulFunctional_apply hs.1, hFD _ (hs.1.isTestKernel_mul_fun hφ hφc)]⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- **A factor that is one near a point of the diagonal keeps the derivative at the point.** -/
theorem firstDerivative_mulFunctional (hμ : IsSmoothPositiveDensity n μ)
    {F : Functional E (1 + k)} (hF : IsDistribution F) (h : IsLocalFunctional μ F)
    {φ : (Fin (1 + k) → M) → ℝ} (hφ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : IsCompact (tsupport φ)) {x : M} (h1 : φ =ᶠ[𝓝 fun _ => x] 1) :
    firstDerivative μ (mulFunctional φ F) x = firstDerivative μ F x := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  have hD' := hD.comp_mul_fun hφ
  rw [firstDerivative_eq_diagDerivative hμ hD hF hFD,
    firstDerivative_eq_diagDerivative hμ hD' (hF.cutoff_spec hφ hφc).1 fun s hs => by
      rw [mulFunctional_apply hs.1, hFD _ (hs.1.isTestKernel_mul_fun hφ hφc)]]
  funext c w
  by_cases hw : IsSmoothKernel w
  swap
  · simp only [diagDerivative, onSmooth_of_not _ hw]
  simp only [diagDerivative, onSmooth_apply _ hw]
  have ht : IsSmoothKernel (firstTensor (fun _ : M => (1 : ℝ)) c w) :=
    isSmoothKernel_firstTensor contMDiff_const c hw
  obtain ⟨hg, es⟩ := diagTranspose_spec hμ hD (ht.mul_fun hφ)
  rw [diagTranspose_eq hμ hg fun f hf hfc => by rw [smul_comm φ]; exact es f hf hfc]
  exact diagTranspose_congr_nhds hμ hD (ht.mul_fun hφ) ht (h1.mono fun y hy => by simp [hy])

end IsLocalFunctional

end BVTheory
