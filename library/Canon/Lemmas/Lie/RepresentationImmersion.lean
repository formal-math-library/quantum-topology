/-
A faithful representation of a compact Lie group is an immersion.
-/
import Canon.Lemmas.Lie.RepresentationDifferential

/-!
# Faithful representations are immersions

## Main results

* `LieGroup.injective_mfderiv_rep`: the differential of a faithful representation is injective
  at every point.
-/

open Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

open ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}

/-- The differential of a faithful representation is injective at every point. -/
theorem injective_mfderiv_rep (hφ : Continuous φ) (hinj : Injective φ) (g : G) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) φ g) := by
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A) φ x := fun x =>
    ((contMDiff_rep hφ) x).mdifferentiableAt (by simp)
  have h1 : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) φ 1) := by
    let D : E →L[ℝ] A := repDeriv φ
    have h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) φ 1 D :=
      ⟨hφ.continuousAt, (hasFDerivAt_rep_param hφ).hasFDerivWithinAt⟩
    have hD : Injective D := repDeriv_injective hφ hinj
    rw [h.mfderiv]
    exact hD
  let L : G → G := fun y => g⁻¹ * y
  let R : G → G := fun y => g * y
  have hL : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) L x := fun x =>
    (contMDiffAt_const.mul contMDiffAt_id : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ L x).mdifferentiableAt
      (by simp)
  have hR : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) R x := fun x =>
    (contMDiffAt_const.mul contMDiffAt_id : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ R x).mdifferentiableAt
      (by simp)
  have hL1 : L g = 1 := inv_mul_cancel g
  have hLinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) L g) := fun v w hvw => by
    have h := mfderiv_comp g (hR (L g)) (hL g)
    rw [show R ∘ L = id from funext fun y => mul_inv_cancel_left g y, mfderiv_id] at h
    have hv := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) R (L g)) hvw
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at hv
    exact hv
  let M : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A (φ g)
  have hM : Injective M := fun a b hab => by
    have h := congrArg (fun x => φ g⁻¹ * x) hab
    simpa [M, ← mul_assoc, ← map_mul] using h
  have hfac : (φ : G → A) = M ∘ φ ∘ L := funext fun y => by
    simp [M, L, ← map_mul]
  rw [hfac, mfderiv_comp g (M.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((hd _).comp g (hL g)), mfderiv_comp g (hd _) (hL g), M.hasMFDerivAt.mfderiv, hL1]
  exact hM.comp (h1.comp hLinj)

end LieGroup
