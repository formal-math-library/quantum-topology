/-
Maps with a linear and a quadratic part, with finitely many real parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Quadratic maps with parameters

Maps with a linear and a quadratic part on the product of a normed space and a space of finitely
many real parameters.

## Main definitions

* `FurtherProofs.PropertyP.quadraticMap`: the map with a linear and a quadratic part.
* `FurtherProofs.PropertyP.parameterLinear`, `FurtherProofs.PropertyP.parameterBilinear`: linear
  and bilinear maps on the product.

## Main results

* `FurtherProofs.PropertyP.hasStrictFDerivAt_quadraticMap`: the derivative.
* `FurtherProofs.PropertyP.exists_forall_quadraticMap_eq_zero`: zeros with given parameters.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The map with the linear part `D` and the quadratic part `B`. -/
def quadraticMap (D : X →L[ℝ] Z) (B : X →L[ℝ] X →L[ℝ] Z) (x : X) : Z := D x + (1 / 2 : ℝ) • B x x

theorem contDiff_quadraticMap (D : X →L[ℝ] Z) (B : X →L[ℝ] X →L[ℝ] Z) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticMap D B) :=
  D.contDiff.add ((B.contDiff.clm_apply contDiff_id).const_smul _)

theorem hasStrictFDerivAt_quadraticMap (D : X →L[ℝ] Z) (B : X →L[ℝ] X →L[ℝ] Z) (x : X) :
    HasStrictFDerivAt (quadraticMap D B) (D + (1 / 2 : ℝ) • (B x + B.flip x)) x := by
  have h1 := B.hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id x)
  refine (D.hasStrictFDerivAt.add (h1.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp

variable {κ : Type*} [Fintype κ]

/-- The linear map with the parts `T` and `c`. -/
def parameterLinear (T : X →L[ℝ] Z) (c : κ → Z) : X × (κ → ℝ) →L[ℝ] Z :=
  T ∘L .fst ℝ X (κ → ℝ) + ∑ k, ((ContinuousLinearMap.proj k) ∘L .snd ℝ X (κ → ℝ)).smulRight (c k)

theorem parameterLinear_apply (T : X →L[ℝ] Z) (c : κ → Z) (z : X × (κ → ℝ)) :
    parameterLinear T c z = T z.1 + ∑ k, z.2 k • c k := by
  simp [parameterLinear]

/-- The bilinear map with the parts `β`, `φ` and `c`. -/
def parameterBilinear (β : X →L[ℝ] X →L[ℝ] Z) (φ : κ → X →L[ℝ] Z) (c : κ → κ → Z) :
    X × (κ → ℝ) →L[ℝ] X × (κ → ℝ) →L[ℝ] Z :=
  β.bilinearComp (.fst ℝ X (κ → ℝ)) (.fst ℝ X (κ → ℝ)) +
    ∑ k, ((ContinuousLinearMap.proj k) ∘L .snd ℝ X (κ → ℝ)).smulRight
      ((2 : ℝ) • φ k ∘L .fst ℝ X (κ → ℝ)) +
    ∑ k, ∑ l, ((ContinuousLinearMap.proj k) ∘L .snd ℝ X (κ → ℝ)).smulRight
      (((ContinuousLinearMap.proj l) ∘L .snd ℝ X (κ → ℝ)).smulRight (c k l))

theorem parameterBilinear_apply (β : X →L[ℝ] X →L[ℝ] Z) (φ : κ → X →L[ℝ] Z) (c : κ → κ → Z)
    (z w : X × (κ → ℝ)) : parameterBilinear β φ c z w = β z.1 w.1 +
      (2 : ℝ) • ∑ k, z.2 k • φ k w.1 + ∑ p : κ × κ, (z.2 p.1 * w.2 p.2) • c p.1 p.2 := by
  simp [parameterBilinear, Fintype.sum_prod_type, Finset.smul_sum, smul_comm (2 : ℝ), mul_smul]

/-- **Zeros with given parameters** exist near a zero at which the derivative in the other variable
is onto. -/
theorem exists_forall_quadraticMap_eq_zero [CompleteSpace X] [CompleteSpace Z] {T : X →L[ℝ] Z}
    (hT : Function.Surjective T) (c : κ → Z)
    (B : X × (κ → ℝ) →L[ℝ] X × (κ → ℝ) →L[ℝ] Z) :
    ∃ ε > (0 : ℝ), ∀ y : κ → ℝ, ‖y‖ ≤ ε → ∃ x, quadraticMap (parameterLinear T c) B (x, y) = 0 := by
  set F := quadraticMap (parameterLinear T c) B
  have h1 := (hasStrictFDerivAt_quadraticMap (parameterLinear T c) B 0).prodMk
    (ContinuousLinearMap.snd ℝ X (κ → ℝ)).hasStrictFDerivAt
  rw [map_zero, map_zero, add_zero, smul_zero, add_zero] at h1
  have h2 : F 0 = 0 := by
    show parameterLinear T c 0 + (1 / 2 : ℝ) • B 0 0 = 0
    rw [map_zero, map_zero, smul_zero, add_zero]
  have h3 := HasStrictFDerivAt.map_nhds_eq_of_surj h1 (LinearMap.range_eq_top.2 fun p => by
    obtain ⟨x, hx⟩ := hT (p.1 - ∑ k, p.2 k • c k)
    refine ⟨(x, p.2), Prod.ext ((parameterLinear_apply T c _).trans ?_) rfl⟩
    rw [hx, sub_add_cancel])
  obtain ⟨ε, hε, h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (h3 ▸ Filter.image_mem_map Filter.univ_mem)
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨⟨x, z⟩, -, hp⟩ := h4 (a := (0, y)) (by simpa [F, h2, Prod.norm_def] using hy)
  obtain rfl : z = y := congrArg Prod.snd hp
  exact ⟨x, congrArg Prod.fst hp⟩

end FurtherProofs.PropertyP
