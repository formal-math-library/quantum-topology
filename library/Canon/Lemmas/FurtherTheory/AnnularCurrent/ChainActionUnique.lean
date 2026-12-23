/-
The action on the annular chains is the one homomorphism with the given values on generators.
-/
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Chains
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Universal

/-!
# `Φ` is determined by its values on the generators

A linear map of `sl₂(∧)_dg` to the operators on the annular chains that respects the bracket of
homogeneous elements, lets `sl₂` act through `V` and its dual and sends `v₂`, `v₋₂`, `d`, `D` to
`∂₊^Lee`, `∂₋`, `∂₀`, `∂₀^Lee` is `KhovanovB.chainAction`, and that one has these properties
(`FurtherTheory.AnnularCurrent.eq_chainAction_iff`).
-/

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram

/-- **`Φ` is the one homomorphism with its values on the generators.** A linear map is
`chainAction` exactly when it respects the bracket of homogeneous elements, restricts to the
tensor product action of `sl₂` and sends `v₂`, `v₋₂`, `d`, `D` to `∂₊^Lee`, `∂₋`, `∂₀`,
`∂₀^Lee`. -/
theorem eq_chainAction_iff (A : AnnularPD)
    (Φ : DgSpace →ₗ[ℂ] Module.End ℂ (EnhancedState A.toPD → ℂ)) :
    Φ = chainAction A ↔
      (∀ (i j : ZMod 2) (p q : DgSpace), p ∈ slTwoWedgeDg.part i → q ∈ slTwoWedgeDg.part j →
        Φ (slTwoWedgeDg.bracket p q) =
          Φ p * Φ q - (-1 : ℂ) ^ (i.val * j.val) • (Φ q * Φ p)) ∧
      (∀ a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
        Φ ((a, 0), 0) = evenOperator ℂ A a.1) ∧
      Φ ((0, slOf 1 0 0), 0) = raiseOperator A ∧ Φ ((0, slOf 0 1 0), 0) = lowerOperator A ∧
      Φ (0, 1, 0, 0) = annularDifferential ℂ A ∧
      Φ (0, 0, 1, 0) = kComponent ℂ phiMulCoeff phiComulCoeff A 0 := by
  constructor
  · rintro rfl
    refine ⟨fun i j p q hp hq => chainAction_bracket A hp hq, fun a => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [chainAction, slEntry, slMatrix, slOf]
  · rintro ⟨hb, ha, hv, hw, hd, hD⟩
    have h1 : ∀ b, (((0, b), 0) : DgSpace) ∈ slTwoWedgeDg.part 1 := fun b => by
      simp [slTwoWedgeDg, dgPart, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentPart]
    have h0 : ∀ a, (((a, 0), 0) : DgSpace) ∈ slTwoWedgeDg.part 0 := fun a => by
      simp [slTwoWedgeDg, dgPart, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentPart]
    have hu : Φ ((0, slOf 0 0 1), 0) = middleOperator A := by
      have h := hb 0 1 _ _ (h0 (slOf 1 0 0)) (h1 (slOf 0 1 0))
      rw [ha, hw] at h
      refine Eq.trans (congrArg Φ ?_) (h.trans ?_)
      · refine Prod.ext (Prod.ext ?_ (Subtype.ext ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp [slTwoWedgeDg, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
            LieSuperalgebraB.currentBracket]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [slOf, Ring.lie_def]
      · simp [middleOperator, slOf]
    have hx : Φ (0, 0, 0, 1) =
        raiseOperator A * lowerOperator A + lowerOperator A * raiseOperator A := by
      have h := hb 1 1 _ _ (h1 (slOf 1 0 0)) (h1 (slOf 0 1 0))
      rw [hv, hw] at h
      refine Eq.trans (congrArg Φ ?_) (h.trans ?_)
      · simp [slTwoWedgeDg, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
          LieSuperalgebraB.currentBracket, slOf, Matrix.trace_fin_two]
        rfl
      · rw [ZMod.val_one, mul_one, pow_one]
        module
    refine LinearMap.ext fun p => ?_
    obtain ⟨⟨a, b⟩, δ, Δ, ξ⟩ := p
    have hp : (((a, b), δ, Δ, ξ) : DgSpace) =
        ((a, 0), 0) + (b.1 0 0 • ((0, slOf 0 0 1), 0) +
          b.1 0 1 • ((0, slOf 1 0 0), 0) + b.1 1 0 • ((0, slOf 0 1 0), 0)) +
          (δ • (0, 1, 0, 0) + (Δ • (0, 0, 1, 0) + ξ • (0, 0, 0, 1))) := by
      refine Prod.ext (Prod.ext (by simp) ?_) (by simp)
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [slOf, CurrentRelations.sl_diag]
    rw [hp]
    simp only [map_add, map_smul, ha, hv, hw, hd, hD, hu, hx]
    simp [chainAction, slEntry, slMatrix, slOf]

end FurtherTheory.AnnularCurrent
