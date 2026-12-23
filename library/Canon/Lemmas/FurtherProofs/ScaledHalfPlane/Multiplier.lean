/-
Multiplication of sections of the half plane with marked points by fields of linear maps.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Space

/-!
# Multipliers

Cut-off functions, changes of frame, of weight and of the marked points are all multiplications of
sections by a field `m` of linear maps that is bounded at the scale.

## Main definitions

* `ScaledHalfPlane.productRule X X' m`: the scaled jet of `m v` from that of `v`.
* `ScaledHalfPlane.IsMultiplier`: the fields that multiply sections.
* `ScaledHalfPlane.consTerm c T`: the sum of the constant `c` and of the term `T`.
-/

open Set Topology
open scoped ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d e : ℕ}

/-- The scaled jet of `m v` for the marked points `X'`, from that of `v` for the points `X`. -/
def productRule (X X' : Finset ℂ) (m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ) (z : ℂ) :
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin e → ℂ) × (Fin e → ℂ) × (Fin e → ℂ) :=
  ((m z).comp (.fst ℝ _ _)).prod
    ((scale X' z • ((fderivWithin ℝ m upperHalf z 1).comp (.fst ℝ _ _) +
        (scale X z)⁻¹ • (m z).comp ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)))).prod
      (scale X' z • ((fderivWithin ℝ m upperHalf z Complex.I).comp (.fst ℝ _ _) +
        (scale X z)⁻¹ • (m z).comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)))))

/-- The field `m` multiplies the sections for `X`, `w`, `F` to sections for `X'`, `w'`, `F'`: it is
smooth, it carries boundary values to boundary values, it and its scaled derivative are bounded by
the quotient of the weights, and near each point it vanishes or the scales are comparable. -/
structure IsMultiplier (X : Finset ℂ) (w : ℂ → ℝ) (F : ℝ → Submodule ℝ (Fin d → ℂ))
    (X' : Finset ℂ) (w' : ℂ → ℝ) (F' : ℝ → Submodule ℝ (Fin e → ℂ)) (c : ℝ)
    (m : ℂ → (Fin d → ℂ) →L[ℝ] Fin e → ℂ) : Prop where
  one_le : 1 ≤ c
  contDiffOn : ContDiffOn ℝ ∞ m (upperHalf \ X)
  boundary : ∀ s : ℝ, (s : ℂ) ∉ X → ∀ x ∈ F s, m s x ∈ F' s
  norm_le : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ), w' z * ‖m z‖ ≤ c * w z
  norm_fderiv_le : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ),
    w' z * (scale X z * ‖fderivWithin ℝ m upperHalf z‖) ≤ c * w z
  comparable : ∀ z ∈ upperHalf \ (X ∪ X' : Finset ℂ), m =ᶠ[𝓝[upperHalf] z] 0 ∨
    (scale X z ≤ c * scale X' z ∧ scale X' z ≤ c * scale X z)

/-- The sum of the constant term `c` of one variable and of the term `T`. -/
def consTerm (c : ℝ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (θ : ℝ) :
    (Fin (d + 1) → ℂ) →L[ℝ] Fin (d + 1) → ℂ :=
  .pi (Fin.cons (c • .proj 0)
    fun k => (ContinuousLinearMap.proj k).comp ((T θ).comp (.pi fun j => .proj j.succ)))

end ScaledHalfPlane

end
