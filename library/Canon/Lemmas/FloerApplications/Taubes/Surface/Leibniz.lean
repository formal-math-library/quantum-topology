/-
The operators of Cauchy-Riemann type on a punctured surface on sums and products.
-/
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Sums and products on a punctured surface

The operator `f ↦ df(X) + i df(iX) + T f` is linear on functions that are differentiable off the
punctures, and it has a product rule for real factors.

## Main results

* `FarFloer.Taubes.surfaceOperator_add`, `FarFloer.Taubes.surfaceOperator_smul`: linearity.
* `FarFloer.Taubes.surfaceOperator_mul`: the product rule.
* `FarFloer.Taubes.surfaceOperator_comp`: the chain rule.
-/

universe u

open Complex EmbeddedContact Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {f g : v.Domain → ℂ} {z : v.Domain}

/-- The operator at a point off the punctures, by the derivative there. -/
theorem surfaceOperator_eq (hz : z ∈ v.interior) {L : ℂ →L[ℝ] ℂ}
    (hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z L) :
    surfaceOperator v X T f z = L (X z) + I * L (I * X z) + T z (f z) := by
  have h : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) = L := hL.mfderiv
  have hz' : z ∉ v.punctures := hz
  simp only [surfaceOperator, if_neg hz', h]

theorem surfaceOperator_of_mem_punctures (hz : z ∈ v.punctures) :
    surfaceOperator v X T f z = 0 := if_pos hz

/-- **The chain rule** for functions of a real function. -/
theorem surfaceOperator_comp {G : v.Domain → ℝ} (hz : z ∈ v.interior)
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) G z) {φ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c (G z)) :
    surfaceOperator v X 0 (fun z => (φ (G z) : ℂ)) z =
      c * surfaceOperator v X 0 (fun z => (G z : ℂ)) z := by
  let L : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) G z
  have h0 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) G z L := hG.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (G z : ℂ)) z (ofRealCLM ∘L L) :=
    ofRealCLM.hasFDerivAt.hasMFDerivAt.comp z h0
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (φ (G z) : ℂ)) z
      (ofRealCLM ∘L (ContinuousLinearMap.toSpanSingleton ℝ c) ∘L L) :=
    ofRealCLM.hasFDerivAt.hasMFDerivAt.comp z (hφ.hasFDerivAt.hasMFDerivAt.comp z h0)
  rw [surfaceOperator_eq hz h1, surfaceOperator_eq hz h2]
  change ((L (X z) * c : ℝ) : ℂ) + I * ((L (I * X z) * c : ℝ) : ℂ) + 0 =
    c * ((L (X z) : ℂ) + I * (L (I * X z) : ℂ) + 0)
  push_cast
  ring

variable (hf : ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)

include hf

theorem surfaceOperator_add (hg : ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) :
    surfaceOperator v X T (f + g) = surfaceOperator v X T f + surfaceOperator v X T g := by
  refine funext fun z => ?_
  rw [Pi.add_apply]
  by_cases hz : z ∈ v.punctures
  · simp only [surfaceOperator_of_mem_punctures hz, add_zero]
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  let K : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z L := (hf z hz).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z K := (hg z hz).hasMFDerivAt
  rw [surfaceOperator_eq hz h1, surfaceOperator_eq hz h2,
    surfaceOperator_eq (L := L + K) hz (h1.add h2), Pi.add_apply, map_add, add_apply, add_apply]
  ring

theorem surfaceOperator_smul (c : ℝ) :
    surfaceOperator v X T (c • f) = c • surfaceOperator v X T f := by
  refine funext fun z => ?_
  rw [Pi.smul_apply]
  by_cases hz : z ∈ v.punctures
  · simp only [surfaceOperator_of_mem_punctures hz, smul_zero]
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z L := (hf z hz).hasMFDerivAt
  rw [surfaceOperator_eq hz h1, surfaceOperator_eq (L := c • L) hz (h1.const_smul c),
    Pi.smul_apply, map_smul, smul_apply, smul_apply]
  simp only [real_smul]
  ring

/-- **The product rule.** -/
theorem surfaceOperator_mul {G : v.Domain → ℝ}
    (hG : ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (G z : ℂ)) z)
    (z : v.Domain) : surfaceOperator v X T (fun z => G z * f z) z =
      G z * surfaceOperator v X T f z + surfaceOperator v X 0 (fun z => (G z : ℂ)) z * f z := by
  by_cases hz : z ∈ v.punctures
  · simp only [surfaceOperator_of_mem_punctures hz, mul_zero, zero_mul, add_zero]
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  let K : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (G z : ℂ)) z
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z L := (hf z hz).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (G z : ℂ)) z K := (hG z hz).hasMFDerivAt
  have h3 : T z (G z * f z) = G z * T z (f z) := by
    rw [← real_smul, map_smul, real_smul]
  rw [surfaceOperator_eq hz h1, surfaceOperator_eq hz h2,
    surfaceOperator_eq (f := fun z => G z * f z) (L := (G z : ℂ) • L + f z • K) hz (h2.mul h1), h3]
  change (G z * L (X z) + f z * K (X z)) + I * (G z * L (I * X z) + f z * K (I * X z)) + _ =
    _ + (K (X z) + I * K (I * X z) + 0) * f z
  ring

end FarFloer.Taubes
