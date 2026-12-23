/-
The charge of connections on isometric four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# The charge and isometries

Isometries preserve the charge of connections.

## Main result

* `FurtherProofs.PropertyP.IsIsometry.charge_pushForm`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- **The density of the charge of the image.** -/
theorem chargeDensity_pushForm [CompleteSpace E] (h : IsIsometry G he e' f φ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (x : M) :
    chargeDensity hf (pushForm he e' φ A) (φ x) = chargeDensity he A x := by
  simp only [chargeDensity, h.curvature_pushForm (hf := hf) he' hA]
  exact congrArg _ (sum_inner_rotated (h.mem x) fun i j => curvature_swap he A i j x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N]
  [BorelSpace N]

/-- **The charge of the image.** -/
theorem charge_pushForm (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    charge hf (pushForm he e' φ A) = charge he A := by
  have := FiniteDimensional.complete ℝ E
  rw [charge, charge, ← (measurePreserving_of_diffeomorph h.mfderiv_eq).integral_comp'
    (f := φ.toHomeomorph.toMeasurableEquiv), h.frameVolume_eq]
  exact congrArg _ (integral_congr_ae (.of_forall fun x => h.chargeDensity_pushForm he' hA x))

end FurtherProofs.PropertyP.IsIsometry
